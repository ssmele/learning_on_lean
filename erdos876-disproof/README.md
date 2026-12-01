# A Lean refutation of Erdős Problem 876 (i)

Erdős asked whether an infinite sum-free set `A = {a₁ < a₂ < ⋯}` (no element is a sum of distinct
smaller elements) can have `a_{n+1} − a_n < n` for all large `n`
([erdosproblems.com/876](https://www.erdosproblems.com/876)). The answer is **no**. This folder proves the
negation of the formal-conjectures statement `Erdos876.erdos_876.parts.i` in Lean 4.33.1 with Mathlib,
using only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Credit

* **The argument is Samuel Korsky's**: *An Integral Criterion for Gaps in Sum-Free Sequences* (2026),
  Theorem 2.1(i) with `F = 1`, linked from the
  [proof-claims page](https://www.erdosproblems.com/forum/thread/876/proof-claims). Liam Price's claim on
  the same page reaches the conclusion through Steve Fan's Corollary 1.2
  ([arXiv 2607.14071](https://arxiv.org/abs/2607.14071)); Fan and Xiao Hu checked it in the comments.
* **The completeness criterion** is Bergelson and Simmons, Acta Arith. 177 (2017), Main Theorem 2.1.
* **The Bergelson–Furstenberg–Weiss and compact-correction machinery** (`E876/Blair254.lean`) is Left to
  Solve's merged Erdős 254 proof, adapted from Will Blair's MIT-licensed formalization of the Starfleet
  Math (Colin Snyder) Erdős 254 proof. Its MIT notice is kept in the file.
* All new Lean code was written by an AI agent (Claude), directed by the repository owner.

## What is new here

* Lean proofs of Korsky's Lemma 3.1, Lemma 3.2, Proposition 3.3 and the §4.1 assembly.
* Bergelson–Simmons Claims 2.13–2.14 in Lean (`E876/Bridge.lean`): the closed correction group from
  divergence at irrational phases plus residue coverage, replacing the Erdős 254 version that needs
  divergence at every phase.
* Divergence of `∑ ‖x_n θ‖` for sequences with linear gaps (`E876/Phases.lean`), via an elementary
  record-minimum bound `(h + h')‖hθ‖ > 1` instead of continued fractions.
* Two fixes to the paper's write-up: Proposition 3.3 is applied to `C = (a_{4n})` itself, and its choice
  `n = d²` does not give a contradiction there; `n = d + d⌊d/16K⌋` does.

## Files

| File | Contents |
|---|---|
| `E876/Translates.lean` | Lemma 3.1 (Erdős's disjoint translates) |
| `E876/Residues.lean` | Lemma 3.2 (stabiliser subgroup in `ZMod q`) |
| `E876/Divisibility.lean` | Proposition 3.3 (divisibility reduction) |
| `E876/Phases.lean` | Proposition 3.5 with `F = 1` |
| `E876/Bridge.lean` | Bergelson–Simmons Claims 2.13–2.14 |
| `E876/Completeness.lean` | Bergelson–Simmons Main Theorem 2.1 |
| `E876/Partition.lean`, `Glue.lean` | grouping, Burr–Erdős growth, transfer lemmas |
| `E876/Setup.lean`, `Main.lean` | from the formal-conjectures statement to the contradiction |
| `submission/` | the single-file Left to Solve submission, built by `scripts/build.py` |

Build (inside a formal-conjectures checkout at the catalogue commit, with an `E876` library entry pointing
here): `lake build E876.Main`. Check the submission: `scripts/check_local.sh <open-math-agents> <formal-conjectures>`.
