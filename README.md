# Lean Collectives

Check collective inputs, results and wait order across PyTorch Distributed ranks with Lean 4.

[中文](README.zh-CN.md) · [Wait-order proof](#format-and-proof-scope) · [Trace v1](#trace-v1) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **Moving one wait earlier created a cycle across three Gloo groups. After a timeout and retry, all six results matched the original run.**

When a PyTorch Distributed job stalls, compare the order of submissions and
waits on each rank. The [wait-order checker](scripts/overlap.py) identifies
which collective each rank must post before another group can finish.

## Find the blocked call

From the repository root, use Lean 4.35.0 via Elan and Python 3.10+.
Replay the saved CPU traces offline with just Lean and the Python standard library.

```sh
lake build
python3 -S scripts/overlap.py examples/overlap.json

# Counterexample, expected exit 1
python3 -S scripts/overlap.py examples/overlap-cycle.json
```

| Rank 0 in the capture | Exit | Calls in `order` | Calls in `drain` |
|---|---|---:|---:|
| [Submit both reductions before waiting](examples/overlap.json) | 0 | 6 | 6 |
| [Wait after the first submission](examples/overlap-cycle.json) | 1 · `wait_cycle` | 3 | 6 |

`order` requires each wait to succeed before the rank continues. Only the
three gathers can finish under this rule in the faulty run. With the 150 ms timeout
and retry, `drain` finds a way to finish all six calls.

Start with `[[2,1],0,[0,1]]` in `blocked`. Rank 0 is waiting for group 0,
so it cannot post group 2's reduction. Moving that submission ahead of the
wait breaks the [cycle](#overlapping-groups-and-blocking-waits) in this
trace. The [Lean proof](Overlap.lean) establishes which schedules are
possible under each wait policy. Backend timing remains an observation.

[Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-collectives)

## Run

For a single completed group, the Lean CLI checks ranks, operation order,
dtypes, counts and individual elements across [six operations](#trace-v1),
including uneven AllToAll splits. No external Lean packages are needed.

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

For the [MoE integration](https://github.com/shencebebetterme/lean-moe-routing), place the two repositories side by side and check the shared expert-parallel traces.

```sh
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport.json
.lake/build/bin/collectives ../lean-moe-routing/examples/ep-transport-bad.json
```

Both traces transmit the supplied buffers faithfully. The second swaps two
job IDs on both sides. The [MoE checker](https://github.com/shencebebetterme/lean-moe-routing)
additionally compares those jobs to the expected dispatch and rejects it.

## Overlapping groups and blocking waits

Three Gloo ranks create groups 0, 1 and 2 with members `[0,1]`, `[1,2]`
and `[0,2]`. Each group performs a synchronous int32 AllGather followed
by an asynchronous int64 AllReduce. In the [baseline run](examples/overlap.json),
rank 0 submits both reductions before waiting. In the [alternate run](examples/overlap-alt.json)
all three ranks do that, using wider buffers and a different gather order.

In the [failure recording](examples/overlap-cycle.json), rank 0 waits one
instruction earlier. After the gathers, each reduction needs a second post.

| Pending group | Rank that still has to post | Group that rank is waiting for |
|---|---|---|
| 0 | 1 | 1 |
| 1 | 2 | 2 |
| 2 | 0 | 0 |

Follow each arrow from the pending group to the group its missing rank is waiting for.

```mermaid
flowchart TD
    A["Group 0"] -->|Rank 1 waits| B["Group 1"]
    B -->|Rank 2 waits| C["Group 2"]
    C -->|Rank 0 waits| A
```

On CPU Gloo, rank 0's `Work.wait` hits a 150 ms limit and raises
`Operation timed out!` while the handle is still pending. The harness then
submits group 2, retries the same handle and finishes all operations.
**All three group traces**, including all inputs and outputs, match the
first run exactly. Requiring the first wait to finish would leave the cycle
intact. The failure certificate proves that distinction.

### Replay the three captures

After `lake build`, only the Python standard library and Lean are needed.

```sh
out=$(mktemp -d)
python3 -S scripts/overlap.py examples/overlap.json --write "$out/Good.lean"
python3 -S scripts/overlap.py examples/overlap.json --verify "$out/Good.lean"
python3 -S scripts/overlap.py examples/overlap-alt.json --write "$out/Alt.lean"
python3 -S scripts/overlap.py examples/overlap-alt.json --verify "$out/Alt.lean"
python3 -S scripts/overlap.py examples/overlap-cycle.json --write "$out/Cycle.lean" || test "$?" -eq 1
python3 -S scripts/overlap.py examples/overlap-cycle.json --verify "$out/Cycle.lean" || test "$?" -eq 1
```

Bare, `--write` and `--verify` commands all replay fresh Lean source with
`--trust=0`. They print JSON and exit 0 on acceptance or 1 on a verified
refusal. Exit 2 covers format, size, usage, I/O, replay and binding errors.
`--write` needs a new file. `--verify` compares regenerated bytes before
replay and never executes the supplied proof. A changed proof or an added
newline in the input produces `certificate mismatch`. The source includes
the input's SHA-256 digest and every typed group and stream.

The `order` field lists a computed completion sequence if every wait blocks
until success. It stops after the three gathers in the failure case.
`blocked` gives triples of pending key, member rank and required key.
`drain` computes an order allowing the recorded timeout and retry. These
orders witness feasibility in the model. They do not measure backend timing.

### Format and proof scope

`gloo-overlap-v1` has three fields, `format`, `groups` and `streams`.
Each entry of `groups` is a v1 trace in group creation order. The overlap
checker supports all five whole-group operations. Use the original v1
checker for `send_recv`. Index `streams` by global rank, with an empty list
for an idle rank. A step is `[kind, group, round]` with zero-based indices.
`timeout` has a fourth field giving the positive wait budget in milliseconds.

The overlap reader decodes JSON strings before passing each group to the
v1 checker. For instance, `"all_\u0067ather"` and `"all_gather"` name the
same operation here. The standalone v1 reader requires the unescaped spelling.
Duplicate keys are rejected even when their spellings differ by an escape.
The certificate binds the original file bytes, so changing the spelling
requires a fresh certificate.

For each `[group, round]`, a member follows exactly one of these histories.

* `sync` posts and immediately waits.
* `submit`, then `wait`, pairs the asynchronous handle with its return.
* `submit`, `timeout`, then `retry`, records a failed wait and its eventual return.

Each member must post all rounds in group order. Waits for distinct handles
can be interleaved. Files are limited to 64 KiB, four ranks, four groups,
four rounds per group, 12 collective calls, 36 steps per rank and eight
elements per buffer.

[Overlap.lean](Overlap.lean) defines an ideal machine. A collective can
complete when **every member can reach its post** through earlier completed
waits. Completed calls stay complete. This makes a ready call remain ready
when other calls finish. The theorem `succeeds_iff` uses this property to
prove that greedy search succeeds exactly when a full execution exists.

* `OverlapReplay.result` derives every group's v1 semantics, membership,
  handle pairing and local post order. It also proves an executable
  sequence covering every call once, plus a next completion from every
  unfinished set. `Progress.extend` gives a finite continuation. These
  guarantees hold both for hard waits and for the recorded returns.
* On a `wait_cycle` refusal, `OverlapReplay.cycle` proves a nonempty directed
  cycle in the reported dependencies. `OverlapReplay.reachable` identifies
  exactly which calls can complete in some execution. Here no ordering
  can finish even one reduction. `blockedBy_sound` shows that each reported
  earlier wait is necessary in every order.
* On the failure recording, `OverlapReplay.recovery` proves all local
  conditions, impossibility of a complete execution with hard waits, and
  successful drain when the timed-out wait can return early. A timeout
  by itself can occur in a feasible program.

The [offline suite](tests/overlap_checks.py) explores the host instruction
interleavings of 512 three-rank programs. Both the CLI logic and the
kernel agree with the separate interpreter for both wait policies. Of
16 blocked programs, 14 can finish after allowing timeouts. A
[typed control](tests/OverlapControl.lean.in) swaps two adjacent commands
without adding a timeout. All local checks, payloads and counters stay
fixed while both the witness and the result become false.

### Reproduce the timeout locally

Use the pinned Linux CPU environment above with PyTorch 2.9.1+cpu and
NumPy 2.3.5. The [collector](scripts/capture_overlap.py) uses loopback, a
file rendezvous, 20-second process group timeouts and a 120-second parent
watchdog. It accepts an empty or absent output directory.

```sh
fresh=$(mktemp -d)
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 .venv/bin/python scripts/capture_overlap.py --out "$fresh"
for name in overlap overlap-alt overlap-cycle; do
    cmp "examples/$name.json" "$fresh/$name.json"
done
```

`scripts/check.sh --gloo` also exercises `--extended`, with 21 runs and
126 collective calls varying the early waiter, gather order and width.
All ten injected waits timed out and recovered. Each recovered run
reproduced its paired successful run's group traces exactly.

## Trust boundary

The model starts at complete, accurately attributed typed observations.
The capture process, group identity, timing and original application intent
remain trusted. The byte comparison, the two decoders, and the build
environment sit outside the kernel proof. A matching certificate cannot
establish who produced a file or whether every rank omitted the same
round. Swaps of indistinguishable successive calls are invisible. Values alone cannot distinguish identical elements.
Sums use mathematical integers and require representable outputs. The v1
checker deals with one completed group at a time. The overlap proof also
assumes complete sequential rank streams, accurate timeout observations,
nonblocking posts and independent buffers. It permits eager completion
after all posts. Intermediate overflow, floating point, tags, hidden
barriers, stream dependencies, resource limits, fairness, wall-clock
liveness and backend implementations are outside these claims.

[Apache-2.0](LICENSE)
