# Erdős 876 (i): plan for a Lean refutation

Target (formal-conjectures `Erdos876.erdos_876.parts.i`, Left to Solve lease held):
no infinite subset-sum-free `A ⊆ ℕ` has `gap A n < n` for all large `n`. We prove `OMA.disproof`.

Mathematics: Samuel Korsky, *An Integral Criterion for Gaps in Sum-Free Sequences* (2026), Theorem 2.1(i)
with F ≡ 1. Independent confirmation of the conclusion: Liam Price's proof claim (via Steve Fan,
arXiv 2607.14071), checked by Fan and Xiao Hu on erdosproblems.com/forum/thread/876/proof-claims.
Completeness criterion: Bergelson–Simmons (Acta Arith. 177, 2017), Main Theorem 2.1.

Base Lean code: `E876/Blair254.lean`, a copy of Left to Solve's merged
`proofs/Erdos254.erdos_254.variants.cassels.lean` (Apache-2.0 repository), itself adapted from Will Blair's
MIT-licensed formalization (github.com/williamjblair/lean-proofs, starfleet/erdos-254; Starfleet Math,
Colin Snyder). Keep the MIT notice and credit in the final file. It is already Lean 4.33.1 and
checker-accepted, so no porting.

## Pieces

| # | Piece | Source | Status |
|---|---|---|---|
| 1 | Eventual `gap < n` ⇒ `a_n ≤ n²/2 + C`; `Nat.nth` plumbing | new | todo |
| 2 | Lemma 3.1, Erdős translates: (r+1)(n−r) ≤ a_n + Σ_{i≤r} a_i | Korsky | done |
| 3 | Lemma 3.2: FS₀(X) misses a residue mod q ⇒ some d>1, d∣q divides all but ≤ d−2 terms | Korsky | done |
| 4 | Prop 3.3 (quadratic growth; n = d + d·⌊d/16K⌋, since n = d² fails for C = a_{4n}): largest D with r(d) ≤ d; FS₀(C/D) hits every residue mod every q | Korsky | done |
| 5 | Record minima: (h + h')‖hθ‖ > 1 for consecutive records (two-term sign argument, no continued fractions); Σψ diverges | new | done |
| 6 | Prop 3.5 (F=1) via Price's Lemma 3.1: ‖x_nθ‖+‖x_{n+1}θ‖ ≥ ψ(K(n+1)) | Price/Korsky | done |
| 7 | Bergelson–Simmons Claims 2.13/2.14: closed correction group from irrational divergence + residue coverage (replaces `exists_closed_torus_correction_group`) | new, uses base `tailLimit` lemmas | done |
| 8 | §4.1 partition: C = {a_{4n}}, groups of D(D−1)+1, averages into B₁,B₂,B₃ with Δ < ∞, reserve u | Korsky | todo |
| 9 | Assembly via `conditional_piecewise_bohr_completeness` and BFW; contradiction with sum-freeness | base + new | todo |
| 10 | Flatten, trim unused base declarations, check with `tools/check.sh` | pipeline from 456 | todo |

Size budget: base ≤ 235 KiB before trimming (~140 KiB needed), new ~150–220 KiB. Cap 512 KiB.

Known paper issues to handle: §4.1 must apply Prop 3.3 to C (not A); "n = ⌊d√2⌋" means ⌊d^√2⌋ (F=1: n = d²).
