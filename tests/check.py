"""Black-box checks against a real capture, including rejected replays."""
import copy
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

BIN = ".lake/build/bin/collectives"


def run(args, status=0):
    p = subprocess.run(args, capture_output=True, text=True)
    if p.returncode != status:
        raise AssertionError((args, p.returncode, p.stdout[:500], p.stderr[:500]))
    return p.stdout


def main():
    capture = Path("examples/gloo.json")
    original = json.loads(capture.read_text())
    with TemporaryDirectory() as folder:
        path = Path(folder) / "trace.json"

        def check(case, status=1):
            path.write_text(case if isinstance(case, str) else json.dumps(case))
            result = run([BIN, path], status)
            if status != 2:
                assert json.loads(result)["valid"] == (status == 0)

        edits = 0
        for i, rank in enumerate(original["ranks"]):
            for k, event in enumerate(rank["events"]):
                for index in range(len(event["output"])):
                    case = copy.deepcopy(original)
                    case["ranks"][i]["events"][k]["output"][index] += 1
                    check(case)
                    edits += 1
                case = copy.deepcopy(original)
                case["ranks"][i]["events"][k]["dtype"] = "int32"
                check(case)
                case = copy.deepcopy(original)
                case["ranks"][i]["events"][k]["input"].append(0)
                check(case)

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

        def single(op, x, y, **extra):
            return dict(version=1, group=[99], ranks=[dict(rank=99, events=[
                dict(op=op, dtype="int32", input=x, output=y, **extra)])])

        check(single("broadcast", [0], [0], root=98))
        check(single("send_recv", [1], [1], send=[1], recv=[1]))
        check(single("all_to_all", [], [], send=[0], recv=[0]), 0)
        check(single("all_reduce", [-2**31], [-2**31]), 0)
        check(single("all_reduce", [2**31], [2**31]))
        check(single("all_reduce", [True], [1]), 2)
        check(single("all_reduce", [], [], extra=0), 2)
        check(single("bogus", [], []), 2)
        check(dict(original, version=2), 2)
        check('{"version":1,' + capture.read_text()[1:], 2)
        check("{}", 2)
        check("[[[[[[[", 2)
        run([BIN], 2)
        run([BIN, Path(folder) / "missing"], 2)
        print(f"Rejected {edits} single-element output corruptions and all invalid metadata cases")

        for file in [capture, Path("examples/bad-split.json")]:
            good = file == capture
            run([BIN, file], 0 if good else 1)
            source = run([BIN, "--emit-lean", file])
            assert f"accept capture = {str(good).lower()}" in source
            lean = Path(folder) / "Replay.lean"
            lean.write_text(source)
            replay = ["lake", "env", "lean", "-DwarningAsError=true", lean]
            print(file, run(replay).strip())
            if good:
                assert "output := [-154]" in source
                lean.write_text(source.replace("output := [-154]", "output := [-153]", 1))
                assert "error" in run(replay, 1)


if __name__ == "__main__":
    main()
