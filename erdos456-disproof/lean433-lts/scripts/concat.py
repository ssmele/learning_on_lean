#!/usr/bin/env python3
"""Concatenate flattened modules into the single Left to Solve submission file.

Usage: concat.py --src DIR (containing Flat/ and order.txt) --out FILE [--header mathlib|fc]

Each module body (everything after its import lines) is appended in the order of order.txt.
With --header fc the file starts with the import the checker requires and ends with
`theorem OMA.disproof`, proved by the flattened `erdos_456_parts_i_disproved`.
"""
import argparse
import os
import re

HEADER = {
    "mathlib": "import Mathlib\n",
    "fc": "import FormalConjectures.ErdosProblems.«456»\n",
}
CREDIT = """
/-!
Erdős Problem 456 (i) is false: `m_n = p_n` on a set of positive lower density.
The argument is David Turturean's (https://www.erdosproblems.com/forum/thread/456/proof-claims,
manuscript https://www.overleaf.com/read/hqwctkrwwkgx#334083, https://github.com/davidturturean/erdos-456).
Source: https://github.com/ssmele/learning_on_lean (erdos456-disproof). Written by an AI agent (Claude).
Bombieri–Vinogradov, Siegel–Walfisz and their prerequisites are adapted from goldbach-lean
(https://github.com/sthubbar/goldbach-lean, entry bombierivinogradov1965, Apache-2.0), whose strong prime number
theorem files are ported from PrimeNumberTheoremAnd (Apache-2.0). Comments were removed and unused declarations
dropped to fit the checker's size limit; see the source repository for the documented originals.
-/
"""
FOOTER = {
    "mathlib": "",
    "fc": "\ntheorem OMA.disproof : ¬ (type_of% @Erdos456.erdos_456.parts.i) := erdos_456_parts_i_disproved\n",
}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--src", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--header", choices=list(HEADER), default="fc")
    a = ap.parse_args()
    order = [l.strip() for l in open(os.path.join(a.src, "order.txt")) if l.strip()]
    parts = [HEADER[a.header], CREDIT]
    for m in order:
        text = open(os.path.join(a.src, "Flat", m.replace(".", "/") + ".lean")).read()
        body = re.sub(r"\A(?:import [^\n]*\n)+", "", text)
        parts.append(body.strip("\n") + "\n")
    parts.append(FOOTER[a.header])
    out = "\n".join(parts)
    open(a.out, "w").write(out)
    print(f"{a.out}: {len(out.encode()) / 1024:.0f} KiB, {out.count(chr(10))} lines")


if __name__ == "__main__":
    main()
