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
lake env leanchecker Collectives Main
"${PYTHON:-python3}" tests/check.py
if [[ ${1:-} == "--gloo" ]]; then
    tmp=$(mktemp -d)
    trap 'rm -f "$tmp/gloo.json" "$tmp/subgroup.json" "$tmp/Replay.lean"; rmdir "$tmp"' EXIT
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
fi
