"""Offline kernel checks, negative controls and a separate host interleaving oracle."""
from copy import deepcopy
from functools import cache
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import overlap

CLI = [sys.executable, "-S", "scripts/overlap.py"]
LEAN = ["lake", "env", "lean", "--trust=0", "-s64000", "-DwarningAsError=true"]
FILES = [Path(f"examples/overlap{s}.json") for s in ("", "-alt", "-cycle")]


def invoke(args, status=0, message=""):
    p = subprocess.run(args, capture_output=True, timeout=180)
    if p.returncode != status or message.encode() not in p.stderr:
        raise AssertionError((args, p.returncode, p.stdout[:2000], p.stderr[:2000]))
    return p.stdout


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(folder):
    reports, proofs = [], []
    for i, path in enumerate(FILES):
        status = int(i == 2)
        proof = folder / f"proof-{i}.lean"
        bare = invoke([*CLI, path], status)
        assert invoke([*CLI, path, "--write", proof], status) == bare
        assert invoke([*CLI, path, "--verify", proof], status) == bare
        report = json.loads(bare)
        assert report["input_sha256"] == sha(path) and report["proof_sha256"] == sha(proof)
        assert report["accepted"] == (status == 0) and report["calls"] == 6
        assert (report["ranks"], report["groups"], report["syncs"], report["submits"]) == (3, 3, 6, 6)
        assert (report["waitAttempts"], report["timeouts"], report["retries"]) == (6+status, status, status)
        assert report["error"] == ("wait_cycle" if status else None)
        reports.append(report)
        proofs.append(proof)

        moved = folder / "moved.json"
        moved.write_bytes(path.read_bytes())
        assert invoke([*CLI, moved, "--verify", proof], status) == bare
        moved.write_bytes(path.read_bytes() + b"\n")
        other = folder / f"extra-lf-{i}.lean"
        replaced = invoke([*CLI, moved, "--write", other], status)
        assert replaced == invoke([*CLI, moved, "--verify", other], status)
        assert json.loads(replaced) == dict(report, input_sha256=sha(moved), proof_sha256=sha(other))
        assert sha(other) != sha(proof)
        for source, candidate in ((moved, proof), (path, other)):
            invoke([*CLI, source, "--verify", candidate], 2, "certificate mismatch")

        marker = folder / "executed"
        candidate = folder / "modified.lean"
        for source in (proof.read_bytes()[:-1],
                       proof.read_bytes() + f'#eval IO.FS.writeFile "{marker}" "bad"\n'.encode()):
            candidate.write_bytes(source)
            invoke([*CLI, path, "--verify", candidate], 2, "certificate mismatch")
            assert not marker.exists() and candidate.read_bytes() == source

    primary, alternate, fault = reports
    assert fault["order"] == [[0, 0], [1, 0], [2, 0]]
    assert fault["blocked"] == [[[0, 1], 1, [1, 1]], [[1, 1], 2, [2, 1]], [[2, 1], 0, [0, 1]]]
    assert fault["drain"] == primary["order"] == fault["order"] + [[2, 1], [1, 1], [0, 1]]
    assert alternate["order"] == [[1, 0], [2, 0], [0, 0], [0, 1], [1, 1], [2, 1]]
    for i, path in enumerate(FILES):
        for j, proof in enumerate(proofs):
            if i != j:
                invoke([*CLI, path, "--verify", proof], 2, "certificate mismatch")
    escaped_group(folder, primary, proofs[0])
    invoke([*CLI, FILES[1], "--write", proofs[0]], 2)
    assert sha(proofs[0]) == primary["proof_sha256"]

    # Compile only issuances made above in this private directory.
    combined = proofs[0].read_text()
    for ns, path in zip(("AltRun", "FaultRun"), proofs[1:]):
        source = path.read_text().removeprefix("import Overlap\n")
        combined += f"namespace {ns}\n{source}end {ns}\n"
    control = folder / "Control.lean"
    control.write_text(combined + Path("tests/OverlapControl.lean.in").read_text())
    invoke([*LEAN, control])
    print("Three Gloo captures, kernel-checked refusal, six source swaps and typed wait-cycle control passed")


def escaped_group(folder, primary, original):
    # The envelope decodes JSON strings. Its digest still identifies the exact
    # input bytes, including the original spelling of a nested operation name.
    path, proof = folder / "escaped.json", folder / "Escaped.lean"
    plain, escaped = b'"all_gather"', br'"all_\u0067ather"'
    raw = FILES[0].read_bytes()
    path.write_bytes(raw.replace(plain, escaped, 1))
    assert raw != path.read_bytes() and json.loads(raw) == json.loads(path.read_bytes())
    issued = invoke([*CLI, path, "--write", proof])
    assert invoke([*CLI, path, "--verify", proof]) == issued
    assert json.loads(issued) == dict(primary, input_sha256=sha(path), proof_sha256=sha(proof))
    assert proof.read_bytes() == original.read_bytes().replace(
        primary["input_sha256"].encode(), sha(path).encode(), 1)
    for source, candidate in ((path, original), (FILES[0], proof)):
        invoke([*CLI, source, "--verify", candidate], 2, "certificate mismatch")

    # The standalone v1 entry point reads its own bytes directly. The envelope
    # also rejects duplicate keys after decoding both spellings.
    group = json.dumps(json.loads(raw)["groups"][0]).encode()
    path.write_bytes(group.replace(plain, escaped, 1))
    invoke([overlap.BIN, path], 2, "unsupported escape")
    path.write_bytes(raw.replace(b'"op":', br'"\u006fp":"all_gather","op":', 1))
    invoke([*CLI, path], 2, "duplicate field")


def adversarial(folder):
    base = json.loads(FILES[0].read_bytes())
    fault = json.loads(FILES[2].read_bytes())
    path = folder / "edited.json"

    def check(edit, expected, original=base):
        data = deepcopy(original)
        edit(data)
        path.write_text(json.dumps(data))
        if expected == "format":
            invoke([*CLI, path], 2)
        else:
            result = json.loads(invoke([*CLI, path], int(expected is not None)))
            assert result["error"] == expected

    def stream(edit, expected="handle", original=base):
        check(lambda data: edit(data["streams"][0]), expected, original)

    check(lambda d: d["groups"][0]["ranks"][1]["events"][1]["output"].append(0), "transport")
    check(lambda d: d.update(groups=[]), "transport")
    check(lambda d: d["streams"].pop(), "participants")
    stream(lambda p: p[0].__setitem__(1, 1), "participants")  # rank 0 is absent
    stream(lambda p: p[0].__setitem__(1, 3), "participants")
    stream(lambda p: p[0].__setitem__(2, 2), "participants")
    stream(lambda p: p.pop())
    stream(lambda p: p.append(p[-1]))
    stream(lambda p: p.insert(2, p[2]))
    stream(lambda p: p[4].__setitem__(0, "retry"))
    stream(lambda p: p[3].__setitem__(3, 0), "handle", fault)
    stream(lambda p: p.__setitem__(slice(3, 5), [p[4], p[3]]), "wait_cycle")
    stream(lambda p: p.pop(0), "group_order")
    stream(lambda p: p.insert(3, p.pop(0)), "group_order")
    # A timeout and retry alone are not a dependency cycle.
    stream(lambda p: p.__setitem__(slice(3, 5), [p[4], p[3]]), None, fault)

    for step in ([], ["unknown", 0, 1], ["timeout", 0, 1], ["sync", 0, 1, 2],
                 ["wait", False, 1], ["wait", -1, 0], ["submit", 0, 0.0],
                 ["submit", 0, 10**20], ["submit", {}, 1], ["wait", None, 0]):
        stream(lambda p: p.append(step), "format")
    for edit in (lambda d: d.update(extra=1), lambda d: d.update(format="v2"),
                 lambda d: d.update(groups=d["groups"] * 2),
                 lambda d: d.update(streams=d["streams"] * 2),
                 lambda d: d["streams"][0].extend(d["streams"][0] * 6),
                 lambda d: d["groups"][0]["ranks"][0]["events"][0].update(input=[0] * 9),
                 lambda d: d["groups"][0]["ranks"][0]["events"][1].update(op="send_recv")):
        check(edit, "format")
    for malformed in (b'{"groups":[],' + FILES[0].read_bytes()[1:], b'{"format":NaN}',
                      b"[" * 2000, b"\xff", FILES[0].read_bytes().ljust(65537)):
        path.write_bytes(malformed)
        invoke([*CLI, path], 2)
    invoke([*CLI, path, "--verify", path, "--write", path], 2)

    # Two separately created groups may have identical membership. Their keys
    # remain distinct. Use other v1 collectives and reverse the wait order.
    t = json.loads(Path("examples/subgroup.json").read_bytes())
    for r in t["ranks"]:
        r["events"] = r["events"][8:11]
    ops = [["submit", g, i] for i in range(3) for g in range(2)]
    row = ops + [["wait", g, i] for _, g, i in reversed(ops)]
    check(lambda d: d.update(groups=[t, t], streams=[row, [], row, row]), None)
    print("Group, wire, handle, FIFO, timeout and malformed input controls passed")


def interleavings(groups, streams, strict):
    """Exhaustively run serialized host actions. No graph or topological search.

    A post advances one program counter. A wait may advance exactly when all
    ranks in the group have actually advanced past the corresponding post.
    These tiny cases have one call per group.
    """
    code = [[] for _ in streams]
    indices = {}
    for rank, stream in enumerate(streams):
        for kind, gid, _, *_ in stream:
            if kind in ("sync", "submit"):
                indices[rank, gid] = len(code[rank])
                code[rank].append(None)
            if kind != "submit" and (strict or kind != "timeout"):
                code[rank].append(gid)

    @cache
    def run(pc):
        outcomes = set()
        finished = True
        for rank, row in enumerate(code):
            if pc[rank] == len(row):
                continue
            finished = False
            gid = row[pc[rank]]
            if gid is None or all(pc[r] > indices[r, gid] for r in groups[gid]["group"]):
                following = list(pc)
                following[rank] += 1
                outcomes.add(run(tuple(following)))
        if len(outcomes) > 1:
            raise AssertionError("some maximal interleavings stalled and others completed")
        return outcomes.pop() if outcomes else finished

    return run((0,) * len(code))


def patterns(a, b):
    def variants(x, y):
        return [
            [["sync", x, 0], ["sync", y, 0]],
            [["submit", x, 0], ["submit", y, 0], ["wait", y, 0], ["wait", x, 0]],
            [["submit", x, 0], ["sync", y, 0], ["wait", x, 0]],
            [["submit", x, 0], ["timeout", x, 0, 10], ["submit", y, 0],
             ["retry", x, 0], ["wait", y, 0]],
        ]
    return variants(a, b) + variants(b, a)


def differential(folder):
    groups = [{"group": r} for r in ([0, 1], [1, 2], [0, 2])]
    calls = [(i, 0) for i in range(3)]
    options = [patterns(r, (r+2) % 3) for r in range(3)]
    # One kernel recomputation per row of the oracle's outcome table.
    source = ["""import Overlap
open Collectives.Overlap
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
def completes (a b c : Stream) (strict : Bool) : Bool :=
  succeeds ⟨[(0,0), (1,0), (2,0)], fun k => [[0,1],[1,2],[0,2]].getD k.1 [],
    [a,b,c].map (List.flatMap (expand strict))⟩
"""]
    for i, choices in enumerate(options):
        source.append(f"def r{i} : List Stream := [" + ",".join(map(overlap.stream_term, choices)) + "]")
    faults = rescued = 0
    for i, first in enumerate(options[0]):
        expected = []
        for b, c in product(options[1], options[2]):
            streams = [first, b, c]
            initial, final = [interleavings(groups, streams, mode) for mode in (True, False)]
            report = overlap.analyze(groups, streams, calls, True)
            assert report["accepted"] == initial and (len(report["drain"]) == 3) == final
            assert not initial or final
            pending = set(calls) - set(report["order"])
            assert pending == {k for k, _, _ in report["blocked"]}
            assert all(q in pending for _, _, q in report["blocked"])
            faults += int(not initial)
            rescued += int(not initial and final)
            expected.append(f"({str(initial).lower()},{str(final).lower()})")
        source.append(f"""example : (r1.flatMap fun b => r2.map fun c =>
    (completes r0[{i}] b c true, completes r0[{i}] b c false)) =
    [{','.join(expected)}] := by decide +kernel""")
    probe = folder / "Interleavings.lean"
    probe.write_text("\n".join(source) + "\n")
    invoke([*LEAN, probe])
    print(f"512 three-rank host programs matched kernel and CLI logic, {faults} cycles, {rescued} recovered")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        differential(Path(tmp))
        replay(Path(tmp))
        adversarial(Path(tmp))
