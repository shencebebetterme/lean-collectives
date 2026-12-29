"""Check input binding and replay a freshly generated proof, never supplied source."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/collectives"
LIMIT = 2 * 1024 * 1024
OPS = {"all_reduce": ".allReduce", "all_gather": ".allGather",
       "reduce_scatter": ".reduceScatter", "all_to_all": ".allToAll",
       "broadcast": ".broadcast", "send_recv": ".sendRecv"}
DTYPES = {"int32": ".int32", "int64": ".int64"}


def number(value):
    # The only input-dependent tokens allowed in the independent Lean term
    # are decimal integers. All names and constructors come from this script.
    if type(value) is not int:
        raise ValueError("expected an integer")
    return str(value)


def vector(values):
    return "[" + ",".join(map(number, values)) + "]"


def event_term(e):
    root = "some " + number(e["root"]) if "root" in e else "none"
    return "⟨" + ",".join([OPS[e["op"]], DTYPES[e["dtype"]],
                           vector(e["input"]), vector(e["output"]),
                           vector(e.get("send", [])), vector(e.get("recv", [])), root]) + "⟩"


def trace_term(data):
    ranks = []
    for rank in data["ranks"]:
        events = ",".join(map(event_term, rank["events"]))
        ranks.append("⟨" + number(rank["rank"]) + ",[" + events + "]⟩")
    return "⟨" + vector(data["group"]) + ",[" + ",".join(ranks) + "]⟩"


def run(args, allowed=(0,)):
    result = subprocess.run(args, cwd=ROOT, capture_output=True)
    if result.returncode not in allowed:
        detail = (result.stderr or result.stdout)[:2048].decode(errors="replace")
        raise ValueError(f"{args[0]} exited {result.returncode} {detail.strip()}")
    return result


def verify(capture, certificate):
    with capture.open("rb") as handle:
        raw = handle.read(LIMIT + 1)
    if len(raw) > LIMIT:
        raise ValueError("input exceeds 2 MiB")

    with TemporaryDirectory() as tmp:
        # Use one snapshot for both CLI calls and the independent Python decode.
        snapshot = Path(tmp) / "input.json"
        snapshot.write_bytes(raw)
        source = run([BIN, "--emit-lean", snapshot]).stdout
        with certificate.open("rb") as handle:
            if handle.read(len(source) + 1) != source:
                raise ValueError("certificate mismatch")

        header = source.split(b"\n", 2)[1]
        prefix = b"-- input "
        if not header.startswith(prefix) or json.loads(header.removeprefix(prefix)).encode() != raw:
            raise ValueError("emitter lost the exact input bytes")
        result = run([BIN, snapshot], allowed=(0, 1))
        report = json.loads(result.stdout)
        valid = result.returncode == 0
        if report["valid"] is not valid:
            raise ValueError("CLI verdict and exit code disagree")

        # A second decoder constructs every typed field, independently of Lean's
        # JSON adapter and Repr. The kernel checks literal agreement by rfl.
        term = trace_term(json.loads(raw))
        checks = f"""
example : Replay.capture = ({term} : Collectives.Trace) := rfl
example : Collectives.accept Replay.capture = {str(valid).lower()} := Replay.verdict
"""
        if valid:
            checks += f"""
example : Collectives.Verified Replay.capture := Replay.semantics
example : Replay.capture.group = {vector(report["group"])} := rfl
example : Replay.capture.rounds = {number(report["rounds"])} := rfl
"""
        else:
            peer = "none" if report["peer"] is None else "some " + number(report["peer"])
            # Reasons are fixed ASCII labels from the checker.
            reason = report["reason"]
            if not reason.isascii() or not all(c.isalnum() or c in " /_" for c in reason):
                raise ValueError("unexpected reason")
            fault = (f'⟨{number(report["round"])},{number(report["slot"])},'
                     f'"{reason}",false,{peer}⟩')
            checks += (f"example : Collectives.firstFailure Replay.capture = some {fault} "
                       ":= Replay.failure\n")
        replay = Path(tmp) / "Replay.lean"
        replay.write_bytes(source + checks.encode())
        run(["lake", "env", "lean", "-DwarningAsError=true", replay])
        return result.returncode, dict(report, verified=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capture", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        status, report = verify(args.capture, args.certificate)
    except (OSError, ValueError, KeyError, TypeError, IndexError) as exc:
        print(exc, file=sys.stderr)
        return 2
    print(json.dumps(report, separators=(",", ":")))
    return status


if __name__ == "__main__":
    sys.exit(main())
