import Mathlib

/-!
# Korsky §4.1: grouping the remaining terms

The terms of `a` at indices not divisible by 4 are `a (rho k)` with `rho k = 4 ⌊k/3⌋ + k % 3 + 1`.
Consecutive groups of `L = D (D - 1) + 1` of them each contain `D` terms in one residue class mod `D`
(pigeonhole); their sum `t g` is divisible by `D` and the averages `s g = t g / D` increase strictly.
A positive increasing sequence with linear gaps satisfies the Burr–Erdős growth condition
`b j ≤ ∑_{i<j} b i + K`.
-/

open Finset

namespace E876

/-- The `k`-th index not divisible by 4. -/
def rho (k : ℕ) : ℕ := 4 * (k / 3) + k % 3 + 1

lemma rho_not_dvd (k : ℕ) : ¬ 4 ∣ rho k := by
  unfold rho; omega

lemma rho_lt_succ (k : ℕ) : rho k < rho (k + 1) := by
  unfold rho; omega

lemma rho_strictMono : StrictMono rho := strictMono_nat_of_lt_succ rho_lt_succ

lemma rho_le (k : ℕ) : rho k ≤ 2 * k + 3 := by unfold rho; omega

lemma le_rho (k : ℕ) : k + 1 ≤ rho k := by unfold rho; omega

/-- Group size. -/
def grp (D : ℕ) : ℕ := D * (D - 1) + 1

lemma grp_pos (D : ℕ) : 0 < grp D := by unfold grp; omega

/-- Pigeonhole: every group contains `D` terms in one residue class modulo `D`. -/
lemma exists_group (a : ℕ → ℕ) {D : ℕ} (hD : 1 ≤ D) (g : ℕ) :
    ∃ G : Finset ℕ, G ⊆ Ico (g * grp D) ((g + 1) * grp D) ∧ #G = D ∧
      ∃ r, ∀ k ∈ G, a (rho k) % D = r := by
  classical
  set s := Ico (g * grp D) ((g + 1) * grp D)
  have hs : #s = grp D := by simp [s, Nat.card_Ico, Nat.succ_mul]
  have hmaps : Set.MapsTo (fun k ↦ a (rho k) % D) s (range D) :=
    fun k _ ↦ mem_range.mpr (Nat.mod_lt _ (by omega))
  have hlt : #(range D) * (D - 1) < #s := by
    rw [card_range, hs]; unfold grp; omega
  obtain ⟨r, -, hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
  obtain ⟨G, hGsub, hGcard⟩ := exists_subset_card_eq (s := s.filter fun k ↦ a (rho k) % D = r)
    (n := D) (by omega)
  refine ⟨G, hGsub.trans (filter_subset _ _), hGcard, r, fun k hk ↦ ?_⟩
  exact (mem_filter.mp (hGsub hk)).2

/-- `D` terms in one residue class have sum divisible by `D`. -/
lemma dvd_sum_of_same_residue {D : ℕ} {G : Finset ℕ} (hG : #G = D) (f : ℕ → ℕ) {r : ℕ}
    (hr : ∀ k ∈ G, f k % D = r) : D ∣ ∑ k ∈ G, f k := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [card_eq_zero] at hG; simp [hG]
  apply (Nat.modEq_zero_iff_dvd).mp
  calc ∑ k ∈ G, f k ≡ ∑ _k ∈ G, r [MOD D] := Nat.ModEq.sum fun k hk ↦ by
        rw [← hr k hk]; exact (Nat.mod_modEq _ _).symm
    _ = D * r := by rw [sum_const, hG, smul_eq_mul]
    _ ≡ 0 [MOD D] := (Nat.modEq_zero_iff_dvd).mpr (dvd_mul_right _ _)

/-- An increasing positive sequence with eventually linear gaps satisfies the Burr–Erdős growth
condition. -/
theorem burr_erdos_growth (b : ℕ → ℕ) (hb : StrictMono b) (hpos : 1 ≤ b 0) (C j₀ : ℕ)
    (hgap : ∀ j, j₀ ≤ j → b (j + 1) ≤ b j + C * (j + 1)) :
    ∃ K, ∀ j, b j ≤ ∑ i ∈ range j, b i + K := by
  have hge : ∀ i, i + 1 ≤ b i := fun i ↦ by
    induction i with
    | zero => omega
    | succ i ih => have := hb (show i < i + 1 by omega); omega
  set J := j₀ + 2 * C + 2 with hJ
  refine ⟨b J, fun j ↦ ?_⟩
  rcases le_or_gt j J with hj | hj
  · have := hb.monotone hj; omega
  · -- `b j ≤ b (j - 1) + C j` and `∑_{i < j - 1} b i ≥ (j - 1) j / 2 ≥ C j`
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h1 := hgap m (by omega)
    have h2 : m * (m + 1) / 2 ≤ ∑ i ∈ range m, b i := by
      have hg : (∑ i ∈ range m, (i + 1)) * 2 = m * (m + 1) := by
        rw [sum_add_distrib, add_mul, Finset.sum_range_id_mul_two]
        simp only [sum_const, card_range, smul_eq_mul, mul_one]
        cases m with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      calc m * (m + 1) / 2 = ∑ i ∈ range m, (i + 1) := by omega
        _ ≤ ∑ i ∈ range m, b i := sum_le_sum fun i _ ↦ hge i
    have h3 : C * (m + 1) ≤ m * (m + 1) / 2 := by
      have hm : 2 * C ≤ m := by omega
      have : 2 * (C * (m + 1)) ≤ m * (m + 1) := by nlinarith
      omega
    rw [sum_range_succ]
    omega

end E876
