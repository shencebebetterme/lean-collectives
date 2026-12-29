"""Reproduce a three-rank Gloo wait cycle with a bounded escape on one rank."""
import argparse
from datetime import timedelta
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

import torch
import torch.distributed as dist
import torch.multiprocessing as mp

ROOT = Path(__file__).resolve().parents[1]
MEMBERS = ([0, 1], [1, 2], [0, 2])
WAIT_MS = 150
GROUP_TIMEOUT = timedelta(seconds=20)
# name, which rank can release the ring, variant, issue all posts, inject early wait
BASIC = (("overlap", 0, 0, False, False), ("overlap-alt", 0, 1, True, False),
         ("overlap-cycle", 0, 0, False, True))


def play(rank, groups, release, variant, post_all, fault):
    stream = []
    events = {gid: [] for gid, members in enumerate(MEMBERS) if rank in members}
    requests = {}

    def values(gid, dtype):
        n = 1 + variant % 3
        sign = -1 if rank == 1 else 1
        return torch.tensor([sign * (1 + rank * 7 + gid * 11 + variant * 13 + j)
                             for j in range(n)], dtype=dtype)

    def record(gid, op, before, after):
        if before.dtype != after.dtype or before.ndim != 1 or after.ndim != 1:
            raise RuntimeError("unexpected buffer type")
        events[gid].append(dict(op=op, dtype=str(before.dtype).split(".")[1],
                                input=before.tolist(), output=after.tolist()))

    # Every rank follows the same global group permutation for the blocking
    # gathers, skipping groups it does not belong to.
    for offset in range(3):
        gid = (variant + offset) % 3
        if gid not in events:
            continue
        before = values(gid, torch.int32)
        outputs = [torch.empty_like(before) for _ in MEMBERS[gid]]
        dist.all_gather(outputs, before, group=groups[gid])
        stream.append(["sync", gid, 0])
        record(gid, "all_gather", before, torch.cat(outputs))

    def post(gid):
        before = values(gid, torch.int64)
        after = before.clone()
        work = dist.all_reduce(after, op=dist.ReduceOp.SUM, group=groups[gid], async_op=True)
        stream.append(["submit", gid, 1])
        requests[gid] = work, before, after

    def finish(gid, retry=False):
        work, before, after = requests.pop(gid)
        if not work.wait() or not work.is_completed():
            raise RuntimeError("work did not complete")
        stream.append(["retry" if retry else "wait", gid, 1])
        record(gid, "all_reduce", before, after)

    previous = (rank + 2) % 3
    post(rank)
    if post_all:
        post(previous)
        finish(previous)
        finish(rank)
    elif rank == release:
        if fault:
            # The partner for our first post cannot issue it yet. A genuine
            # bounded Gloo Work.wait must fail and leave the Work pending.
            work = requests[rank][0]
            try:
                work.wait(timeout=timedelta(milliseconds=WAIT_MS))
            except RuntimeError as exc:
                if str(exc) != "Operation timed out!" or work.is_completed():
                    raise
                stream.append(["timeout", rank, 1, WAIT_MS])
            else:
                raise RuntimeError("expected a real timeout on the blocked work")
        post(previous)
        finish(rank, retry=fault)
        finish(previous)
    else:
        finish(rank)
        post(previous)
        finish(previous)
    if requests:
        raise RuntimeError("unretired handle")
    return dict(stream=stream, events=events)


def worker(rank, folder, cases):
    torch.set_num_threads(1)
    dist.init_process_group("gloo", init_method=(folder / "store").as_uri(),
                            rank=rank, world_size=3, timeout=GROUP_TIMEOUT)
    try:
        groups = []
        for members in MEMBERS:
            group = dist.new_group(members, backend="gloo", timeout=GROUP_TIMEOUT)
            if rank in members:
                if (dist.get_process_group_ranks(group) != members or
                        members[dist.get_rank(group)] != rank or dist.get_backend(group) != "gloo"):
                    raise RuntimeError("unexpected process group")
            groups.append(group)
        observations = {name: play(rank, groups, *args) for name, *args in cases}
        (folder / f"rank-{rank}.json").write_text(json.dumps(observations), encoding="utf-8")
    finally:
        dist.destroy_process_group()


def collect(folder, cases):
    # The parent also limits startup, cleanup and failed peer scenarios.
    ctx = mp.spawn(worker, args=(folder, cases), nprocs=3, join=False)
    deadline = time.monotonic() + 120
    try:
        while not ctx.join(timeout=1):
            if time.monotonic() >= deadline:
                raise TimeoutError("Gloo capture exceeded 120 s")
    finally:
        for p in ctx.processes:
            if p.is_alive():
                p.terminate()
                p.join(2)
                if p.is_alive():
                    p.kill()
                    p.join(2)
    ranks = [json.loads((folder / f"rank-{i}.json").read_bytes()) for i in range(3)]
    for name, *_ in cases:
        groups = []
        for gid, members in enumerate(MEMBERS):
            rows = [dict(rank=i, events=ranks[i][name]["events"][str(gid)]) for i in members]
            groups.append(dict(version=1, group=members, ranks=rows))
        yield name, dict(format="gloo-overlap-v1", groups=groups,
                         streams=[entry[name]["stream"] for entry in ranks])


def validate(folder, results, cases):
    reports = {}
    for name, _, _, _, fault in cases:
        path = folder / (name + ".json")
        path.write_text(json.dumps(results[name], indent=2) + "\n", encoding="utf-8")
        result = subprocess.run([sys.executable, "-S", "scripts/overlap.py", path],
                                cwd=ROOT, capture_output=True, timeout=150)
        if result.returncode != int(fault):
            raise RuntimeError((name, result.returncode, result.stderr[:1024]))
        report = reports[name] = json.loads(result.stdout)
        if (report["error"] != ("wait_cycle" if fault else None) or
                len(report["blocked"]) != (3 if fault else 0) or
                len(report["drain"]) != 6 or report["timeouts"] != int(fault)):
            raise RuntimeError((name, report))
        if fault:
            good = name.removesuffix("-cycle")
            if (results[name]["groups"] != results[good]["groups"] or
                    reports[good]["order"] != report["drain"]):
                raise RuntimeError("recovery changed the wire observations or completion order")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--extended", action="store_true",
                        help="add 18 Gloo runs varying the gate, group order and payload width")
    args = parser.parse_args()
    if torch.__version__ != "2.9.1+cpu":
        parser.error("install requirements-gloo.txt for this Work.wait behavior")
    if args.out.exists() and (not args.out.is_dir() or any(args.out.iterdir())):
        parser.error("--out must be empty or absent")
    os.environ["GLOO_SOCKET_IFNAME"] = "lo"
    cases = list(BASIC)
    if args.extended:
        for release in range(3):
            for variant in range(1, 4):
                for fault in (False, True):
                    name = f"gate-{release}-{variant}" + ("-cycle" if fault else "")
                    cases.append((name, release, variant, False, fault))

    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        results = dict(collect(folder, cases))
        validate(folder, results, cases)
        args.out.mkdir(parents=True, exist_ok=True)
        for name, *_ in BASIC:
            with (args.out / (name + ".json")).open("xb") as f:
                f.write((folder / (name + ".json")).read_bytes())
    print(json.dumps(dict(backend="gloo", torch=torch.__version__, ranks=3, groups=3,
                          captures=len(cases), waitCycles=sum(c[-1] for c in cases),
                          calls=6 * len(cases), timeoutMs=WAIT_MS)))


if __name__ == "__main__":
    main()
