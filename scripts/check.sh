#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if (( $# > 1 )) || [[ $# == 1 && $1 != "--gloo" ]]; then
    echo 'Usage: scripts/check.sh [--gloo]' >&2
    exit 2
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake --wfail build
lake env lean -DwarningAsError=true tests/Audit.lean
lake env leanchecker Collectives Overlap Main
"${PYTHON:-python3}" tests/check.py
"${PYTHON:-python3}" -S tests/overlap_checks.py
if [[ ${1:-} == "--gloo" ]]; then
    tmp=$(mktemp -d)
    clean_gloo_captures() {
        rm -f "$tmp/gloo.json" "$tmp/subgroup.json" "$tmp/Replay.lean"
        if [[ -d "$tmp/overlap" ]]; then
            rm -f "$tmp/overlap/"{overlap,overlap-alt,overlap-cycle}.json
            rmdir "$tmp/overlap"
        fi
        rmdir "$tmp"
    }
    trap clean_gloo_captures EXIT
    "${PYTHON:-python3}" scripts/gloo.py --export "$tmp/gloo.json"
    "${PYTHON:-python3}" scripts/gloo.py --ranks 4 --subgroup --repeat 2 --export "$tmp/subgroup.json"
    for name in gloo subgroup; do
        cmp "$tmp/$name.json" "examples/$name.json"
        .lake/build/bin/collectives --emit-lean "$tmp/$name.json" > "$tmp/Replay.lean"
        "${PYTHON:-python3}" scripts/verify.py "$tmp/$name.json" "$tmp/Replay.lean"
    done
    for n in 2 3 4; do
        "${PYTHON:-python3}" scripts/gloo.py --ranks "$n" --repeat 12
    done
    "${PYTHON:-python3}" scripts/capture_overlap.py --extended --out "$tmp/overlap"
    for name in overlap overlap-alt overlap-cycle; do
        cmp "$tmp/overlap/$name.json" "examples/$name.json"
    done
fi
