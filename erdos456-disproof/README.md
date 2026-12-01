# A Lean disproof of Erdős Problem 456 (i)

Let `p_n` be the least prime `≡ 1 (mod n)` and `m_n` the least `k` with `n ∣ φ(k)`.
Erdős asked whether `m_n < p_n` for almost all `n`
([erdosproblems.com/456](https://www.erdosproblems.com/456)).

This project proves in Lean 4 that the answer is **no**: `m_n = p_n` holds on a set of
positive lower density. Precisely, there is `c > 0` with

    #{n < X : m_n = p_n} ≥ c · X    for all large X.

**Credit.** The mathematical argument is David Turturean's. He announced the result on the
erdosproblems.com forum, in [a comment on the problem's thread](https://www.erdosproblems.com/forum/thread/456)
and in [a proof claim](https://www.erdosproblems.com/forum/thread/456/proof-claims), with a
[manuscript](https://www.overleaf.com/read/hqwctkrwwkgx#334083). His own Lean formalization,
[davidturturean/erdos-456](https://github.com/davidturturean/erdos-456), states ten background results from
the literature (Bombieri–Vinogradov, Siegel–Walfisz, Brun–Titchmarsh, Fan–Pomerance and others) as
assumptions. This project follows his argument and proves everything in Lean from Mathlib, with no assumed
results; Bombieri–Vinogradov and Siegel–Walfisz come from goldbach-lean (see below). Some steps take
different routes from the manuscript, for example the tightness bound `Phi_tight` in place of the
Fan–Pomerance transfer.

The final theorem refutes the formal-conjectures statement of
`Erdos456.erdos_456.parts.i`:

```lean
-- lean435/Erdos456Work/Check.lean
open scoped Classical in
def FCStatement : Prop :=
  Tendsto (fun N ↦ (Nat.count (fun n ↦
      sInf { k | 0 < k ∧ n ∣ Nat.totient k } < sInf { k | Nat.Prime k ∧ Nat.ModEq n k 1 }) N : ℝ) /
    (N : ℝ)) atTop (𝓝 1)

theorem FC_eq : FCStatement = Erdos456Final.Statement_i := rfl
theorem erdos_456_parts_i_disproved : ¬ FCStatement
-- 'erdos_456_parts_i_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The definitions of `p` and `m` are copied verbatim from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
`FormalConjectures/ErdosProblems/456.lean`. `FC_eq` checks by `rfl` that the refuted
statement is the formal-conjectures one, written with fully qualified names.

## Status and caveats

* **Kernel-checked, not yet reviewed.** No `sorry`, no `axiom` declarations, no
  `native_decide`. Before any public claim this needs an independent rebuild and a
  number theorist's reading of the argument.
* **Dependency.** Bombieri–Vinogradov and Siegel–Walfisz are imported from
  [goldbach-lean](https://github.com/sthubbar/goldbach-lean), entry
  `bombierivinogradov1965`. Those proofs are sorry-free and kernel-checked but AI-written
  and, per that repository, not reviewed by a human expert. The zero-free region and the
  strong prime number theorem there are ported from PrimeNumberTheoremAnd (Apache-2.0).
* **Lean version.** Lean 4.35.0-rc3 with the matching Mathlib. The Left to Solve checker
  pins Lean 4.33 and cannot import goldbach-lean; `lean433-lts/` holds a single-file Lean 4.33.1
  version for it (see its README).
* **Ineffective.** The constants are astronomically large (factors like `e^5832`), and
  Siegel–Walfisz is ineffective. This proves positive density, not a usable bound.
* All Lean code in this folder was written by an AI agent (Claude), directed by the
  repository owner.

## Build

The Lean project is in `lean435/` (Lean 4.35.0-rc3, the reference proof). The Lean 4.33.1
single-file port for Left to Solve is in `lean433-lts/`.

```
cd lean435
lake exe cache get
lake build Erdos456Work.Check
```

A clean build from scratch takes about 12 minutes on 8 cores.

`Sieve` takes about a minute, `Goldfeld` about 6 minutes, and the remaining modules
seconds to a minute each. The first build also compiles goldbach-lean's `LeanLab`.

## The argument

The outline follows Turturean's manuscript.

1. **Density reduction** (`disproof_of_density`). A set of `n` with `m_n = p_n` and
   positive upper density refutes the statement.
2. **Population** (`goldfeld_ev`, Goldfeld's method). For `1 ≤ b ≤ log X`, at least
   `X/(4 log bX)` of the `n < X` have `bn + 1` prime and a prime factor `P` with `P² > bX`.
   Uses Bombieri–Vinogradov, Siegel–Walfisz and a one-form Selberg sieve (`bt_lite`).
3. **First prime.** Delete `n` with an earlier prime `in + 1`, `i < b` (two-form sieve).
   For the rest `p_n = bn + 1`, and different `b` give disjoint sets.
4. **Witnesses.** For `n = P s` with `P > b s`, `m_n < p_n` forces a divisor `g` of `s`
   and `u ≥ 1` with `g u P + 1` prime and `g u · m(s/g) < b s` (`witness_divisor`).
5. **Tightness.**
   * D (`weighted_sum_bounded`): `Σ_d w^Ω(d)/m(d) < ∞` for `w ≤ 1/2`.
   * E (`Phi_tight`): `Φ(s) = Σ_{d∣s, d>1} d/m(d)` is bounded outside a set of small
     logarithmic density.
6. **Witness count** (`W_total`). Three-form sieve over `(P, guP+1, bsP+1)`. The
   resultant factor `U(bd − u)` is averaged over `b` by the AP-mean lemma (`ap_mean`).
7. **Count** (`density_at`, `main_density`). With `ε` small, the survivors number at
   least `(ε/64)·X`.

`notes/` holds the working design notes, including a gap found and fixed in step 6.
`numerics/` holds the C programs behind the numerical exploration (about 66% of
`n ≤ 10^6` have `m_n = p_n`).

## Layout

| File | Contents |
|---|---|
| `lean435/Erdos456Work/Sieve.lean` | `p`, `m`; Selberg sieve port; 2-form, 3-form and (x, cx+1) sieves; Mertens, Chernoff and Rankin bounds; D1 recursion; D; E |
| `lean435/Erdos456Work/Goldfeld.lean` | Brun–Titchmarsh-lite; Goldfeld lower bound `goldfeld_ev` |
| `…/Reduction.lean` | statement, density reduction, m ≤ p, first-prime lemma, per-n criterion, AP-mean lemma, auxiliary sums |
| `…/GoodSet.lean` | the good set (population minus deletions) and the counting inequality |
| `…/EarlierPrime.lean` | deletion of n with an earlier prime in + 1 |
| `…/Irregular.lean` | deletion of n whose cofactor s is irregular (Φ(s) or U(s) too large) |
| `…/WitnessInner.lean` | witness deletion: the inner sum over b, using the AP-mean lemma |
| `…/WitnessTuples.lean` | witness deletion: injection into tuples (s, g, u, P), Φ reindexing |
| `…/WitnessTotal.lean` | witness deletion: total over b ≤ B |
| `…/DeletionTotals.lean` | the earlier-prime and irregular deletions summed over b |
| `…/Population.lean` | the population sum and facts about the sieve level W |
| `…/AlgebraHelpers.lean` | real-number inequalities used in the final count |
| `…/Remainders.lean` | bounds on the sieve remainder terms |
| `…/APError.lean` | the AP-mean error term |
| `…/DensityAt.lean` | `density_at`: the count at a single X |
| `…/MainTheorem.lean` | `main_density` and `erdos_456_parts_i_false` |
| `…/Check.lean` | fully qualified statement and the final theorem |

The modules form one import chain in the order listed above, so an edit recompiles only that
file and the ones after it.
