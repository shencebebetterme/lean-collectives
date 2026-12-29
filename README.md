# Lean Collectives

[中文](README.zh-CN.md) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory) · [MoE integration](https://github.com/shencebebetterme/lean-moe-routing) · [Apache-2.0](LICENSE)

Verify completed PyTorch Distributed traces in Lean 4. The checker matches ranks, operation order, dtypes, counts and individual elements across six communication operations, including uneven AllToAll splits.

[Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-collectives)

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

## When totals hide a split mismatch

In [bad-split.json](examples/bad-split.json), both ranks send and receive the
right **total** lengths. Rank 0 sends two elements to rank 1, but rank 1
attributes only one element to rank 0. The checker reports the directed
edge, even though the flattened values look right.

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
The regular CLI can check larger records without emitting a certificate.
Zero-length buffers are legal when the operation permits them. A group or
trace with no participants or no rounds is always rejected.

## Verify a certificate against a capture

After `lake build`, use Python 3.10+ with the standard library.

```sh
.lake/build/bin/collectives --emit-lean examples/gloo.json > /tmp/CollectivesReplay.lean
python3 scripts/verify.py examples/gloo.json /tmp/CollectivesReplay.lean
.lake/build/bin/collectives --emit-lean examples/bad-split.json > /tmp/BadSplit.lean
python3 scripts/verify.py examples/bad-split.json /tmp/BadSplit.lean  # expected exit 1
```

Emission exits 0 for either verdict. [Verification](scripts/verify.py) returns
0 for verified acceptance and 1 for verified rejection. Both print the usual
JSON with `"verified":true`. Exit 2 means invalid arguments, input, size,
certificate mismatch or replay failure. A different file, even one with
just an extra newline, yields `certificate mismatch` on stderr if it still
decodes. Regenerate certificates after changing the checker or input.

The verifier reads the capture once. It regenerates the certificate from
that snapshot and compares **all bytes**, including the original JSON in a
quoted comment. It never runs the supplied Lean file. It compiles the
freshly generated proof in a private temporary directory, with a second
literal built independently by Python's JSON decoder. Lean checks equality
of both typed records by `rfl`. Running Lean directly on an arbitrary file
can execute code and does not establish this binding. Certificates disclose
the full capture, including all payloads.

### What is proved

* [Collectives.lean](Collectives.lean) proves `no_failure_iff`, connecting
  the first-failure CLI to `accept`. The executable uses an array lookup
  optimization for sums, justified by a proved `@[csimp]` equality.
* In every positive certificate, `Replay.semantics : Verified capture`
  follows from `accepted_semantics` and the kernel-computed verdict alone.
  The group and rounds are nonempty. Every slot refers to a real event.
  `SlotSpec` covers the actual operation at every slot, with common dtype,
  value bounds, and operation agreement. Each reduction column has one
  actual summand per source. Gather preserves group order and broadcast
  refers to an existing agreed global root.
* Exchange checks prove complete split vectors, matching directed counts,
  one non-self peer in each direction for send/recv, and the entire
  receiver concatenation. `accepted_transfer` identifies the same value at
  both prefix-sum offsets. `reassemble` handles zero-length segments.
  `Replay.routing` applies specifically to exchange rounds.
* The kernel recomputes both verdicts with `decide +kernel`. A rejection
  proves the first failed check including its reason and coordinates.
  This is a soundness result for acceptance and an exact diagnostic for
  rejection. It does not claim completeness for all backend behavior.

## Local checks and PyTorch differential runs

```sh
scripts/check.sh
python3.13 -m venv .venv
.venv/bin/python -m pip install -r requirements-gloo.txt
PYTHON=.venv/bin/python scripts/check.sh --gloo
```

The offline suite audits axioms, runs leanchecker, corrupts all 142 observed
outputs one at a time, removes 279 fields individually, checks numeric and
size boundaries, and tests certificate substitution, appended code, and
byte changes. It also covers an AllReduce-only positive case and empty
transfers.

The Linux CPU suite runs [PyTorch Gloo](scripts/gloo.py) with loopback and
a file rendezvous. It reproduces the [three-process world](examples/gloo.json)
and the [subgroup of global ranks 0, 2 and 3](examples/subgroup.json) byte
for byte and verifies fresh certificates for both. The subgroup has 12
rounds across int64 and int32. Its first broadcast uses global rank 2 at
group slot 1. Further differential runs compare actual outputs with Lean
for 72 rounds each on 2, 3 and 4 processes, varying widths, splits and roots.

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
The capture process, group identity, timing and original application intent
remain trusted. The byte comparison, the two decoders, and the build
environment sit outside the kernel proof. A matching certificate cannot
establish who produced a file or whether every rank omitted the same
round. Swaps of indistinguishable successive calls are invisible. Values alone cannot distinguish identical elements.
Sums use mathematical integers and require representable outputs. Intermediate
overflow, floating point, multi-group interleavings, tags, liveness,
deadlock freedom and backend implementations are outside these claims.
