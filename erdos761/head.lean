import FormalConjectures.ErdosProblems.«761»
import Mathlib

-- Reduction Erdos761.erdos_761.parts.ii.R1 of Erdős Problem 761 — ii
-- Credit: @ssmele
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `χ`, `ζ`, `δ` for the chromatic, cochromatic and dichromatic numbers. What `main` proves:
part (ii) holds as soon as the Erdős and Neumann-Lara question holds for graphs of bounded clique
number. H1 and H2 are, word for word, the two steps of the merged reduction
`Erdos761.erdos_761.parts.i.R1` by @rickmanelius, and every lemma below up to `exists_clique_map`
is copied from that file (the two isomorphism lemmas are generalised from `Fin n` to any type).

* Every proper colouring is a cocolouring, so `ζ(G) ≤ χ(G)`.
* A graph containing a clique on `9 ^ k` vertices has `δ ≥ k`: orient the clique as the
  lexicographic power of the cyclic triangle (rickmanelius's argument).
* Otherwise `G` is `K_(9^k)`-free with `χ(G) ≥ ζ(G) ≥ m`, and H1 or H2 give `δ(G) ≥ k`.
* In both cases the subgraph `H = ⊤`, a copy of `G`, has `δ(H) = δ(G) ≥ k`.

The split is tight: for a `K_w`-free graph, replacing each clique class of a cocolouring by
singletons gives `χ ≤ (w - 1) ζ`, so part (ii) restricted to bounded clique number is the same as
H1 and H2. Cochromatic structure adds nothing beyond the clique case; the open core is the
Erdős and Neumann-Lara question for `K_w`-free graphs, already open for `δ ≥ 3`.
-/

namespace OMA.R_Erdos761_erdos_761_parts_ii_R1

/-- For every `w` there is `m` such that every finite `K_w`-free graph with chromatic number at
least `m` has dichromatic number at least `3`. -/
def H1 : Prop :=
  ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (3 : ℕ∞) ≤ Erdos761.dichromaticNumber G

/-- For every `k ≥ 4` and every `w` there is `m` such that every finite `K_w`-free graph with
chromatic number at least `m` has dichromatic number at least `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ Erdos761.dichromaticNumber G

