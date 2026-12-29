"""Check overlapping group traces and replay an input-bound Lean certificate."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify import BIN, ROOT, trace_term

LIMIT = 64 * 1024
KINDS = {"sync", "submit", "wait", "timeout", "retry"}
REASONS = {"transport": "transport", "participants": "participants", "handle": "handle",
           "group_order": "groupOrder", "wait_cycle": "waitCycle"}


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("duplicate field")
        result[key] = value
    return result


def integer(token):
    if len(token.lstrip("-")) > 20:
        raise ValueError("integer exceeds 20 digits")
    return int(token)


def no_float(_):
    raise ValueError("expected plain integer")


def bounded(values, maximum):
    if type(values) is not list or len(values) > maximum:
        raise ValueError(f"expected list of at most {maximum} entries")
    return values


def decode(raw, folder):
    """The v1 executable validates all original group fields before emission."""
    if len(raw) > LIMIT:
        raise ValueError("input exceeds 64 KiB")
    data = json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_int=integer,
                      parse_float=no_float, parse_constant=no_float)
    if (type(data) is not dict or set(data) != {"format", "groups", "streams"}
            or data["format"] != "gloo-overlap-v1"):
        raise ValueError("expected gloo-overlap-v1 with groups and streams")
    groups = bounded(data["groups"], 4)
    streams = bounded(data["streams"], 4)
    for stream in streams:
        for step in bounded(stream, 36):
            if (type(step) is not list or not step or type(step[0]) is not str or step[0] not in KINDS
                    or len(step) != (4 if step[0] == "timeout" else 3)
                    or any(type(n) is not int or n < 0 for n in step[1:])):
                raise ValueError("malformed stream step")

    wire = True
    calls = []
    for i, trace in enumerate(groups):
        path = folder / "group.json"
        path.write_text(json.dumps(trace), encoding="utf-8")
        proc = subprocess.run([BIN, path], cwd=ROOT, capture_output=True, timeout=30)
        if proc.returncode not in (0, 1):
            raise ValueError(f"group {i}: " + proc.stderr[:500].decode(errors="replace").strip())
        wire = wire and proc.returncode == 0
        bounded(trace["group"], 4)
        for rank in bounded(trace["ranks"], 4):
            for event in bounded(rank["events"], 4):
                if event["op"] == "send_recv":
                    raise ValueError("point-to-point transfers require the v1 checker")
                for field in ("input", "output"):
                    bounded(event[field], 8)
                for field in ("send", "recv"):
                    bounded(event.get(field, []), 4)
        count = len(trace["ranks"][0]["events"]) if trace["ranks"] else 0
        calls.extend((i, index) for index in range(count))
    if len(calls) > 12:
        raise ValueError("at most 12 collective calls")
    return groups, streams, calls, wire


def local_fault(groups, streams, calls, wire):
    if not groups or not wire:
        return "transport"
    if any(r >= len(streams) for g in groups for r in g["group"]):
        return "participants"
    if any((g, i) not in calls or r not in groups[g]["group"]
           for r, p in enumerate(streams) for _, g, i, *_ in p):
        return "participants"
    for stream in streams:
        history = defaultdict(list)
        for op, g, i, *timeout in stream:
            if timeout == [0]:
                return "handle"
            history[g, i].append(op)
        if any(h not in (["sync"], ["submit", "wait"], ["submit", "timeout", "retry"])
               for h in history.values()):
            return "handle"
    for r, stream in enumerate(streams):
        for gid, group in enumerate(groups):
            issued = [i for op, g, i, *_ in stream if op in ("sync", "submit") and g == gid]
            expected = [i for g, i in calls if g == gid and r in group["group"]]
            if issued != expected:
                return "group_order"
    return None


def requirements(streams, strict):
    """Collect the ordered list of earlier waits for each first post."""
    rows = {}
    for r, stream in enumerate(streams):
        waits = []
        for kind, g, i, *_ in stream:
            key = (g, i)
            if kind in ("sync", "submit"):
                rows.setdefault((r, key), tuple(waits))
            if kind in ("sync", "wait", "retry") or (kind == "timeout" and strict):
                waits.append(key)
    return rows


def schedule(groups, streams, calls, strict):
    dependencies = requirements(streams, strict)
    order = []
    while True:
        for key in calls:
            if key in order:
                continue
            if all((r, key) in dependencies and all(q in order for q in dependencies[r, key])
                   for r in groups[key[0]]["group"]):
                order.append(key)
                break
        else:
            return order


def blocked_by(groups, streams, calls, done):
    edges = []
    for key in calls:
        if key in done:
            continue
        for rank in groups[key[0]]["group"]:
            if rank >= len(streams):
                continue
            for op, g, i, *_ in streams[rank]:
                if op in ("sync", "submit") and (g, i) == key:
                    break
                if op != "submit" and (g, i) not in done:
                    edges.append((key, rank, (g, i)))
                    break
    return edges


def analyze(groups, streams, calls, wire):
    reason = local_fault(groups, streams, calls, wire)
    strict = schedule(groups, streams, calls, True)
    observed = schedule(groups, streams, calls, False)
    if reason is None and len(strict) != len(calls):
        reason = "wait_cycle"
    counts = Counter(step[0] for p in streams for step in p)
    return dict(accepted=reason is None, error=reason, ranks=len(streams), groups=len(groups),
                calls=len(calls), syncs=counts["sync"], submits=counts["submit"],
                waitAttempts=sum(counts[k] for k in ("wait", "timeout", "retry")),
                timeouts=counts["timeout"], retries=counts["retry"], order=strict,
                drain=observed, blocked=blocked_by(groups, streams, calls, strict))


def tuple_list(items):
    # The only recursive values here are tuples of validated natural numbers.
    def literal(item):
        if type(item) is tuple:
            return "(" + ",".join(map(literal, item)) + ")"
        if type(item) is int and item >= 0:
            return str(item)
        raise ValueError("expected a natural number")
    return "[" + ",".join(map(literal, items)) + "]"


def stream_term(stream):
    steps = []
    for op, g, i, *timeout in stream:
        if op not in KINDS:
            raise ValueError("unknown operation")
        term = ".timeout " + str(timeout[0]) if timeout else "." + op
        steps.append(f"({term},({g},{i}))")
    return "[" + ",".join(steps) + "]"


def source(groups, streams, report, digest):
    body = ",\n    ".join(map(trace_term, groups))
    ranks = ",\n    ".join(map(stream_term, streams))
    totals = [report[k] for k in ("ranks", "groups", "calls", "syncs", "submits",
                                  "waitAttempts", "timeouts", "retries")]
    error = report["error"]
    reason = "some ." + REASONS[error] if error else "none"
    lines = [
        "import Overlap",
        "-- input SHA256 " + digest,
        "namespace OverlapReplay",
        "open Collectives.Overlap",
        "set_option maxHeartbeats 8000000",
        "set_option maxRecDepth 16384",
        f"def sample : Recording :=\n  ⟨[{body}],\n   [{ranks}]⟩",
    ]
    if error is None:
        lines.extend([
            "theorem checked : check sample = true := by decide +kernel",
            "theorem result : Result sample := sound checked",
        ])
    else:
        lines.append("theorem rejected : check sample = false := by decide +kernel")
    lines.extend([
        f"theorem diagnosis : diagnose sample = {reason} := by decide +kernel",
        f"theorem counts : statistics sample = {tuple_list(totals)} := by decide +kernel",
        f"theorem order : schedule (requested sample) = {tuple_list(report['order'])} := by decide +kernel",
        f"theorem drain : schedule (observed sample) = {tuple_list(report['drain'])} := by decide +kernel",
        "theorem blockers : blockedBy (requested sample) (schedule (requested sample)) =",
        f"    {tuple_list(report['blocked'])} := by decide +kernel",
    ])
    if error == "wait_cycle":
        lines.extend([
            "theorem cycle : WaitCycle (requested sample) := wait_cycle diagnosis",
            "theorem reachable (k : Key) : (∃ d, Run (requested sample) [] d ∧ k ∈ d) ↔",
            f"    k ∈ {tuple_list(report['order'])} := by rw [← mem_schedule, order]",
        ])
    if error == "wait_cycle" and len(report["drain"]) == report["calls"]:
        lines.extend([
            "theorem recovery : LocalSpec sample ∧ ¬Feasible (requested sample) ∧",
            "    Completion (observed sample) :=",
            "  recovered diagnosis (by decide +kernel)",
        ])
    return ("\n".join(lines + ["end OverlapReplay", ""])).encode()


def run(args):
    with args.input.open("rb") as f:
        raw = f.read(LIMIT + 1)
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        decoded = decode(raw, folder)
        report = analyze(*decoded)
        report["input_sha256"] = hashlib.sha256(raw).hexdigest()
        proof = source(*decoded[:2], report, report["input_sha256"])
        report["proof_sha256"] = hashlib.sha256(proof).hexdigest()
        if args.verify is not None:
            with args.verify.open("rb") as f:
                if f.read(len(proof) + 1) != proof:
                    raise ValueError("certificate mismatch")

        # Never pass a caller's proof file to Lean. Compile only our own
        # deterministic source, generated from one bounded snapshot.
        fresh = folder / "OverlapReplay.lean"
        fresh.write_bytes(proof)
        proc = subprocess.run(["lake", "env", "lean", "--trust=0", "-s64000",
                               "-DwarningAsError=true", fresh], cwd=ROOT,
                              capture_output=True, timeout=120)
        if proc.returncode:
            raise ValueError("kernel replay failed: " +
                             (proc.stderr or proc.stdout)[:2048].decode(errors="replace"))
        if args.write is not None:
            with args.write.open("xb") as f:
                f.write(proof)
        print(json.dumps(report, sort_keys=True))
        return 0 if report["accepted"] else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("input", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, metavar="NEW.lean")
    mode.add_argument("--verify", type=Path, metavar="PROOF.lean")
    try:
        return run(parser.parse_args())
    except (OSError, ValueError, TypeError, IndexError, KeyError, RecursionError,
            subprocess.TimeoutExpired) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
