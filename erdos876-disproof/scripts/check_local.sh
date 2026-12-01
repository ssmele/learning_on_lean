#!/bin/bash
# Run Left to Solve's own checker (tools/check.sh, tools/lint.py from origin/main) on the submission file.
# Usage: scripts/check_local.sh <open-math-agents checkout> <formal-conjectures checkout at the pinned commit>
set -euo pipefail
OMA="$(cd "$1" && pwd)"; FC="$(cd "$2" && pwd)"
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ID=Erdos876.erdos_876.parts.i
R="$(mktemp -d)"; trap 'rm -rf "$R"' EXIT
mkdir -p "$R/tools" "$R/data" "$R/proofs"
for f in $(git -C "$OMA" ls-tree --name-only origin/main tools/) data/catalog.json; do
  git -C "$OMA" show "origin/main:$f" > "$R/$f" 2>/dev/null || true
done
chmod +x "$R/tools/"*.sh 2>/dev/null || true
cp "$HERE/submission/$ID.lean" "$R/proofs/"
cd "$R"
python3 -I tools/lint.py "proofs/$ID.lean" data/catalog.json | python3 -c 'import json,sys; d=json.load(sys.stdin); print("lint ok:", d["ok"], d["errors"])'
OMA_FC="$FC" /usr/bin/time -f 'compile: wall %es, cpu %Us, max rss %MKB' tools/check.sh "proofs/$ID.lean" verdict.json || true
python3 -c 'import json; d=json.load(open("verdict.json")); print("verdict:", d["verdict"], "-", d["reason"])'
