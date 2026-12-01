#!/usr/bin/env python3
"""Build the single-file Left to Solve submission for Erdos876.erdos_876.parts.i from E876/*.lean.

The base module E876/Blair254.lean (Left to Solve's merged Erdős 254 proof, adapted from Will Blair's
MIT-licensed formalization) is included without its Erdős-254-specific tail (namespace OMA.Cassels),
then each of our modules in dependency order, each wrapped in a section so its `open`s stay local.
"""
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ORDER = ["Translates", "Residues", "Divisibility", "Phases", "Bridge", "Completeness", "Partition",
         "Glue", "Setup", "Main"]
HEADER = "import FormalConjectures.ErdosProblems.«876»\n"
CREDIT = """
/-!
Erdős Problem 876 (i) is false: no infinite sum-free set has `a (n+1) - a n < n` for all large `n`.
The argument is Samuel Korsky's, An Integral Criterion for Gaps in Sum-Free Sequences (2026), Theorem 2.1(i)
with F = 1, linked from https://www.erdosproblems.com/forum/thread/876/proof-claims ; Liam Price's proof
claim there reaches the same conclusion via Steve Fan's Corollary 1.2 (arXiv 2607.14071). The irrational
phase divergence follows Price's Lemma 3.1, with an elementary record-minimum bound instead of continued
fractions. The completeness criterion is Bergelson and Simmons, Acta Arith. 177 (2017), Main Theorem 2.1.
Source: https://github.com/ssmele/learning_on_lean (erdos876-disproof). Lean code written by an AI agent
(Claude). The Bergelson-Furstenberg-Weiss and compact correction machinery below is Left to Solve's merged
Erdős 254 proof, adapted from Will Blair's MIT-licensed formalization (Starfleet Math); its notice follows.
-/
"""
FOOTER = "\ntheorem OMA.disproof : ¬ (type_of% @Erdos876.erdos_876.parts.i) := E876.erdos_876_parts_i_disproved\n"


def body(path):
    text = open(path, encoding="utf-8").read()
    return re.sub(r"\A(?:import [^\n]*\n)+", "", text).strip("\n") + "\n"


def main():
    base = body(os.path.join(ROOT, "E876", "Blair254.lean"))
    cut = base.index("namespace OMA.Cassels")
    base = base[:cut].rstrip("\n") + "\n"
    parts = [HEADER, CREDIT, base]
    for m in ORDER:
        parts.append("section\n\n" + body(os.path.join(ROOT, "E876", m + ".lean")) + "\nend\n")
    parts.append(FOOTER)
    out = "\n".join(parts)
    dst = os.path.join(ROOT, "submission", "Erdos876.erdos_876.parts.i.lean")
    open(dst, "w", encoding="utf-8").write(out)
    print(f"{dst}: {len(out.encode()) / 1024:.0f} KiB, {out.count(chr(10))} lines")


if __name__ == "__main__":
    main()
