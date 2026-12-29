"""Black-box checks against world/subgroup Gloo captures and their certificates."""
import copy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

BIN = ".lake/build/bin/collectives"
VERIFY = [sys.executable, "scripts/verify.py"]
WORLD = Path("examples/gloo.json")
SUBGROUP = Path("examples/subgroup.json")
BAD = Path("examples/bad-split.json")


def run(args, status=0, diagnostic=None):
    p = subprocess.run(args, capture_output=True, text=True)
    if p.returncode != status or (diagnostic and diagnostic not in p.stderr):
        raise AssertionError((args, p.returncode, p.stdout[:500], p.stderr[:500]))
    return p.stdout


def single(op, x, y, *, dtype="int32", **extra):
    event = dict(op=op, dtype=dtype, input=x, output=y, **extra)
    return dict(version=1, group=[99], ranks=[dict(rank=99, events=[event])])


def mutations(check, original):
    edits, omissions = 0, 0
    for i, rank in enumerate(original["ranks"]):
        for k, event in enumerate(rank["events"]):
            for index in range(len(event["output"])):
                case = copy.deepcopy(original)
                case["ranks"][i]["events"][k]["output"][index] += 1
                check(case)
                edits += 1
            case = copy.deepcopy(original)
            row = case["ranks"][i]["events"][k]
            row["dtype"] = "int32" if row["dtype"] == "int64" else "int64"
            check(case)
            case = copy.deepcopy(original)
            case["ranks"][i]["events"][k]["input"].append(0)
            check(case)
            for key in event:
                case = copy.deepcopy(original)
                del case["ranks"][i]["events"][k][key]
                check(case, 1 if key in ("root", "send", "recv") else 2)
                omissions += 1
        for key in rank:
            case = copy.deepcopy(original)
            del case["ranks"][i][key]
            check(case, 2)
            omissions += 1
    for key in original:
        case = copy.deepcopy(original)
        del case[key]
        check(case, 2)
        omissions += 1
    return edits, omissions


def boundaries(check, path):
    original = json.loads(WORLD.read_bytes())

    def mutated(change):
        case = copy.deepcopy(original)
        change(case["ranks"][0]["events"])
        check(case)

    mutated(lambda xs: xs.reverse())
    mutated(lambda xs: xs.pop())
    mutated(lambda xs: xs[4].update(root=0))
    mutated(lambda xs: xs[3].update(send=[0, 3, 3]))
    mutated(lambda xs: xs[5].update(send=[1, 0, 0]))
    check(dict(original, group=[1, 0, 2]))
    check(dict(original, ranks=original["ranks"][:-1]))
    check(dict(original, group=[], ranks=[]))
    check(dict(version=1, group=[0], ranks=[dict(rank=0, events=[])]))
    case = copy.deepcopy(original)
    case["ranks"][1]["rank"] = case["group"][1] = 0
    check(case)

    # Same values, wrong counts. The zero fallback in the implementation must
    # not hide a missing summand, short chunk or nonexistent broadcast root.
    for op in ("all_reduce", "all_gather", "reduce_scatter"):
        row = dict(op=op, dtype="int64", input=[0], output=[0])
        short = dict(row, input=[])
        check(dict(version=1, group=[3, 8], ranks=[
            dict(rank=3, events=[row]), dict(rank=8, events=[short])]))
    check(single("reduce_scatter", [0], []))
    check(single("broadcast", [], [], root=98))
    check(single("send_recv", [1], [1], send=[1], recv=[1]))
    check(single("send_recv", [], [], send=[0], recv=[0]))
    check(single("all_to_all", [], [], send=[0], recv=[0]), 0)
    check(single("all_to_all", [], [], send=[10**19], recv=[10**19]))
    check(single("all_reduce", [], []), 0)
    check(single("all_reduce", [], [], root=99))
    check(single("all_gather", [], [], send=[0]))
    subgroup = json.loads(SUBGROUP.read_bytes())
    for rank in subgroup["ranks"]:
        assert rank["events"][4]["root"] == 2
        rank["events"][4]["root"] = 1  # group slot, not the global root
    check(subgroup)

    # Every wire is consistent, but a two-peer send is outside send_recv.
    for op, status in [("all_to_all", 0), ("send_recv", 1)]:
        ranks = []
        for i in range(3):
            split = [int(j != i) for j in range(3)]
            row = dict(op=op, dtype="int32", input=[0, 0], output=[0, 0],
                       send=split, recv=split)
            ranks.append(dict(rank=i, events=[row]))
        check(dict(version=1, group=[0, 1, 2], ranks=ranks), status)

    for bits in (32, 64):
        top = 2 ** (bits - 1)
        for x, status in [(-top, 0), (top - 1, 0), (top, 1), (-top - 1, 1)]:
            check(single("all_reduce", [x], [x], dtype=f"int{bits}"), status)
        ranks = [dict(rank=i, events=[
            dict(op="all_reduce", dtype=f"int{bits}", input=[x], output=[-top])])
                 for i, x in enumerate([top - 1, 1])]
        check(dict(version=1, group=[0, 1], ranks=ranks))

    check(single("all_reduce", [True], [1]), 2)
    check(single("all_reduce", [1.0], [1]), 2)
    check(single("all_reduce", [], [], extra=0), 2)
    check(single("bogus", [], []), 2)
    check(dict(original, version=2), 2)
    check('{"version":1,' + WORLD.read_text()[1:], 2)
    check(WORLD.read_text().replace('"rank": 0', '"rank": 1, "rank": 0', 1), 2)
    check("{}", 2)
    check("[[[[[[[", 2)
    check(single("all_reduce", [10**20], [0]), 2)
    check(single("all_gather", [0] * 4097, []), 2)
    check(single("all_to_all", [], [], send=[0]*65, recv=[]), 2)
    check(dict(original, group=list(range(65))), 2)
    # Full rank and width limits exercise the proven array implementation.
    wide = dict(op="all_reduce", dtype="int64", input=[1] * 4096, output=[64] * 4096)
    check(dict(version=1, group=list(range(64)),
               ranks=[dict(rank=i, events=[wide]) for i in range(64)]), 0)
    run([BIN, "--emit-lean", path], 2, "exceeds replay limits")
    padded = json.dumps(original).ljust(2 * 1024 * 1024)
    check(padded, 0)
    check(padded + " ", 2)
    path.write_bytes(b"\xff")
    run([BIN, path], 2)
    run([BIN], 2)
    run([BIN, path.with_name("missing")], 2)
    case = single("all_gather", [0] * 65, [0] * 65)
    check(case, 0)
    run([BIN, "--emit-lean", path], 2, "exceeds replay limits")
    case = single("all_reduce", [], [])
    case["ranks"][0]["events"] *= 17
    check(case, 0)
    run([BIN, "--emit-lean", path], 2, "exceeds replay limits")
    case["ranks"][0]["events"] *= 16
    check(case, 2)


def certificates(folder, check):
    lean = folder / "Replay.lean"
    trace = folder / "trace.json"

    def prove(file, status):
        report = json.loads(run([BIN, file], status))
        source = run([BIN, "--emit-lean", file])
        assert f"accept capture = {str(status == 0).lower()}" in source
        assert ("theorem semantics : Verified capture" if not status else
                "theorem failure : firstFailure capture") in source
        lean.write_text(source)
        verified = json.loads(run([*VERIFY, file, lean], status))
        assert verified == dict(report, verified=True)
        return source

    good = prove(WORLD, 0)
    prove(SUBGROUP, 0)
    prove(BAD, 1)
    check(single("all_reduce", [1], [1]), 0)
    prove(trace, 0)  # there is no routing round in this capture
    check(single("all_to_all", [], [], send=[0], recv=[0]), 0)
    prove(trace, 0)
    check(dict(version=1, group=[], ranks=[]))
    prove(trace, 1)

    def mismatch(file=WORLD):
        assert not run([*VERIFY, file, lean], 2, "certificate mismatch")

    # A second legitimate capture with an unchanged verdict. Broadcast ignores
    # nonroot input values, but a certificate must still distinguish them.
    other = json.loads(WORLD.read_bytes())
    other["ranks"][0]["events"][4]["input"][0] += 1
    check(other, 0)
    prove(trace, 0)
    mismatch()
    lean.write_text(good)
    mismatch(trace)
    mismatch(BAD)
    trace.write_bytes(WORLD.read_bytes() + b"\n")
    mismatch(trace)
    other = json.loads(WORLD.read_bytes())
    other["ranks"][0]["events"][0]["send"] = []
    check(other, 0)
    mismatch(trace)
    trace.write_bytes(WORLD.read_bytes().replace(b"\n", b"\r\n"))
    mismatch(trace)
    prove(trace, 0)

    # The supplied file is never loaded into Lean. This command would create
    # a marker if a verifier compiled the claimed certificate before comparison.
    marker = folder / "unexpected"
    lean.write_text(good + f'#eval IO.FS.writeFile "{marker}" "executed"\n')
    mismatch()
    assert not marker.exists()
    lean.write_text(good[:-1])
    mismatch()
    assert "output := [-154]" in good
    lean.write_text(good.replace("output := [-154]", "output := [-153]", 1))
    mismatch()
    # This last test runs only a local numeric mutation of our own emitter.
    assert "error" in run(["lake", "env", "lean", "-DwarningAsError=true", lean], 1)
    print("Replayed both verdicts, rejected substitutions, byte changes and appended code")


def main():
    with TemporaryDirectory() as tmp:
        folder = Path(tmp)
        path = folder / "trace.json"

        def check(case, status=1):
            path.write_text(case if isinstance(case, str) else json.dumps(case))
            result = run([BIN, path], status)
            if status != 2:
                assert json.loads(result)["valid"] == (status == 0)

        for capture in (WORLD, SUBGROUP):
            edits, omissions = mutations(check, json.loads(capture.read_bytes()))
            print(capture, f"rejected {edits} output corruptions and {omissions} omissions")
        boundaries(check, path)
        certificates(folder, check)


if __name__ == "__main__":
    main()
