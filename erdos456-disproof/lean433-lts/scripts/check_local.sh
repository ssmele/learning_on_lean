#!/bin/bash
# Run Left to Solve's own checker on the submission file, as CI does.
# Usage: scripts/check_local.sh <open-math-agents checkout> <formal-conjectures checkout at the pinned commit> [max KiB]
# The checker scripts are taken from origin/main of the open-math-agents checkout. The proof is over the 512 KiB cap,
# so a size exception (default 2048 KiB) is simulated in a scratch copy of tools/large_proofs.txt: this tests every
# other rule exactly, and the real exception must still be granted by the maintainers.
set -euo pipefail
OMA="$(cd "$1" && pwd)"; FC="$(cd "$2" && pwd)"; KIB="${3:-2048}"
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ID=Erdos456.erdos_456.parts.i
R="$(mktemp -d)"; trap 'rm -rf "$R"' EXIT
mkdir -p "$R/tools" "$R/data" "$R/proofs"
for f in tools/check.sh tools/lint.py tools/oma_audit.lean tools/large_proofs.txt data/catalog.json; do
  git -C "$OMA" show "origin/main:$f" > "$R/$f"
done
chmod +x "$R/tools/check.sh"
echo "$ID $KIB   # local simulation of a size exception" >> "$R/tools/large_proofs.txt"
cp "$HERE/submission/$ID.lean" "$R/proofs/"
cd "$R"
python3 -I tools/lint.py "proofs/$ID.lean" data/catalog.json | python3 -c 'import json,sys; d=json.load(sys.stdin); print("lint ok:", d["ok"], d["errors"])'
OMA_FC="$FC" /usr/bin/time -f 'compile: wall %es, cpu %Us, max rss %MKB' tools/check.sh "proofs/$ID.lean" verdict.json || true
python3 -c 'import json; d=json.load(open("verdict.json")); print("verdict:", d["verdict"], "-", d["reason"])'
