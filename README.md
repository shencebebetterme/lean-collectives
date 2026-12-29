# Lean Collectives

[中文](README.zh-CN.md) · [Lean Portfolio](https://github.com/shencebebetterme/lean-portfolio) · [MoE integration](https://github.com/shencebebetterme/lean-moe-routing) · [Apache-2.0](LICENSE)

Check a completed distributed run from the buffers each process observed.
In [bad-split.json](examples/bad-split.json), both ranks send and receive the
right **total** lengths. Rank 0 sends two elements to rank 1, but rank 1
attributes only one element to rank 0. The checker reports the directed
edge, even though the flattened values look right.

## Run

Use Lean 4.35.0 via Elan. No external Lean packages are needed.

```sh
lake build
.lake/build/bin/collectives examples/gloo.json
.lake/build/bin/collectives examples/bad-split.json  # expected exit 1
```

The normal command prints JSON. Exit 0 accepts, 1 rejects, 2 means usage,
I/O, format or size error. A rejection gives the first failing check,
zero-based round, group slot and optional peer slot. Group-wide failures
use round and slot zero.

```json
{"peer":1,"reason":"send/recv count","round":0,"slot":0,"valid":false}
```

## Trace v1

Supply one nonempty, ordered group of distinct global rank IDs. The ranks
must occur in that same order. Event index identifies a round. Every rank
must supply the same positive number of events and agree on the operation
and dtype for each round. Payloads are flat signed int32 or int64 lists.
All counts are **scalar elements**, including when flattening rows.

```json
{"version":1,"group":[3,8],"ranks":[
  {"rank":3,"events":[{"op":"all_to_all","dtype":"int64","input":[10,11,12],"output":[10,20],"send":[1,2],"recv":[1,1]}]},
  {"rank":8,"events":[{"op":"all_to_all","dtype":"int64","input":[20],"output":[11,12],"send":[1,0],"recv":[2,0]}]}
]}
```

| op | Semantics |
|---|---|
| all_reduce | Every output equals the elementwise sum of equal-length inputs. |
| all_gather | Concatenate equal-length inputs in group order on every rank. |
| reduce_scatter | Split the elementwise sum into equal contiguous chunks in group order. |
| broadcast | Copy the input at the agreed global `root` ID. All input lengths agree. |
| all_to_all | `send` and `recv` are group-length vectors in peer order. Counts may differ or be zero. Each directed pair must agree on count and data. |
| send_recv | Same split convention, one positive non-self send and one positive non-self receive per rank. This models a completed batch of untagged transfers. |

Only broadcast has a root. Other than the two split operations, omit splits
or use empty lists. Use plain decimal integers up to 20 digits, no escapes,
duplicate keys or unknown fields. Limits are 2 MiB per file, 64 ranks,
256 events per rank and 4096 elements per buffer. Use small trusted inputs
for replay (at most 8 ranks, 16 events per rank and 64 elements per buffer).
Large cases may require additional kernel resources.

## Kernel replay

```sh
.lake/build/bin/collectives --emit-lean examples/gloo.json > /tmp/CollectivesReplay.lean
lake env lean -DwarningAsError=true /tmp/CollectivesReplay.lean
```

Emission exits 0 for either verdict. Use the normal command for CI gating.
Check the generated typed literals against the intended capture. The kernel
recomputes the verdict with `decide +kernel`. A positive certificate also
specializes the routing theorem to every eligible round and receiver.

[Collectives.lean](Collectives.lean) proves participation and per-round
agreement. `accepted_regular` establishes the reference result for the four
operations without splits. `accepted_transfer` identifies a common value at
the source and destination prefix-sum offsets for each transferred element.
`reassemble` proves a partition covers the original buffer, including
zero-length segments. `accepted_output` reconstructs the entire receiver
from source blocks, excluding gaps and trailing values.

## Local checks and PyTorch differential runs

```sh
scripts/check.sh
python3.13 -m venv .venv
.venv/bin/python -m pip install -r requirements-gloo.txt
PYTHON=.venv/bin/python scripts/check.sh --gloo
```

The offline suite needs Python 3.10+ and Lean. It audits axioms, runs
leanchecker, corrupts each of 42 observed output elements separately,
tests metadata and malformed inputs, replays both verdicts and ensures
an edited positive certificate fails. The optional Linux CPU suite
uses [PyTorch Gloo](scripts/gloo.py) with loopback and a file rendezvous.
It reproduces [the three-process capture](examples/gloo.json) byte for
byte, then checks 72 rounds each on 2, 3 and 4 processes across both dtypes,
varying widths, split vectors and broadcast roots.

With a sibling checkout, try the shared expert-parallel trace.

```sh
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport.json
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport-bad.json
```

Both traces transmit the supplied buffers faithfully. The second swaps two
job IDs on both sides. The [MoE checker](https://github.com/shencebebetterme/lean-moe-routing)
additionally compares those jobs to the expected dispatch and rejects it.

## Trust boundary

The model starts at complete, accurately attributed typed observations.
Capture, JSON decoding, group identity, timing and the original application
intent remain trusted. Equal successive calls with indistinguishable data
cannot reveal a swap. Values alone cannot distinguish identical elements.
Sums use mathematical integers and require representable outputs. Intermediate
overflow, floating point, multi-group interleavings, tags, liveness,
deadlock freedom and backend implementations are outside these claims.
