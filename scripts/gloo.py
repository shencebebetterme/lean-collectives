"""Capture completed CPU ops. Run the checker on the actual rank-local buffers."""
import argparse
import json
import os
from datetime import timedelta
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

import torch
import torch.distributed as dist
import torch.multiprocessing as mp


def worker(rank, n, folder, repeats):
    dist.init_process_group("gloo", init_method=(folder / "store").as_uri(),
                            rank=rank, world_size=n, timeout=timedelta(seconds=60))
    try:
        events = []
        for sample in range(repeats):
            dtype = torch.int64 if sample % 2 == 0 else torch.int32
            rng = random.Random(1000 * sample + rank)

            def tensor(size):
                return torch.tensor([rng.randrange(-100, 101) for _ in range(size)], dtype=dtype)

            def record(op, before, after, **extras):
                events.append(dict(op=op, dtype=str(before.dtype).split(".")[1],
                                   input=before.tolist(), output=after.tolist(), **extras))

            width = 1 + sample % 4
            x = tensor(width)
            y = x.clone()
            dist.all_reduce(y)
            record("all_reduce", x, y)

            ys = [torch.empty_like(x) for _ in range(n)]
            dist.all_gather(ys, x)
            record("all_gather", x, torch.cat(ys))

            rows = tensor(n * width)
            dist.reduce_scatter_tensor(y, rows)
            record("reduce_scatter", rows, y)

            split_rng = random.Random(sample)
            splits = [[split_rng.randrange(4) for j in range(n)] for i in range(n)]
            send = splits[rank]
            recv = [row[rank] for row in splits]
            a = tensor(sum(send))
            b = torch.empty(sum(recv), dtype=dtype)
            dist.all_to_all_single(b, a, recv, send)
            record("all_to_all", a, b, send=send, recv=recv)

            root = (sample + 1) % n
            y = x.clone()
            dist.broadcast(y, src=root)
            record("broadcast", x, y, root=root)

            src, dst = (rank - 1) % n, (rank + 1) % n
            y = torch.empty_like(x)
            requests = dist.batch_isend_irecv([
                dist.P2POp(dist.isend, x, dst), dist.P2POp(dist.irecv, y, src)])
            for request in requests:
                request.wait()
            record("send_recv", x, y, send=[width if j == dst else 0 for j in range(n)],
                   recv=[width if j == src else 0 for j in range(n)])
        (folder / str(rank)).write_text(json.dumps(dict(rank=rank, events=events)))
    finally:
        dist.destroy_process_group()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--export", type=Path)
    parser.add_argument("--ranks", type=int, default=3, choices=[2, 3, 4])
    parser.add_argument("--repeat", type=int, default=1, choices=range(1, 41))
    args = parser.parse_args()
    os.environ.setdefault("GLOO_SOCKET_IFNAME", "lo")
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        group = list(range(args.ranks))
        mp.spawn(worker, args=(args.ranks, folder, args.repeat), nprocs=args.ranks)
        ranks = [json.loads((folder / str(rank)).read_text()) for rank in group]
        path = args.export or folder / "trace.json"
        path.write_text(json.dumps(dict(version=1, group=group, ranks=ranks), indent=2) + "\n")
        subprocess.run([".lake/build/bin/collectives", path], check=True)


if __name__ == "__main__":
    main()
