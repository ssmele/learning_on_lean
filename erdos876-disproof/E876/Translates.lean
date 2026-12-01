import Mathlib

/-!
# Korsky, Lemma 3.1 (Erdős's disjoint translates)

For a strictly increasing sum-free sequence `a 0 < a 1 < ⋯` (no term is a sum of distinct earlier terms)
and `r < n`, the `r + 1` translates `{a r, …, a (n-1)} + (a 0 + ⋯ + a (j-1))`, `j ≤ r`, are disjoint
subsets of `[1, a (n-1) + (a 0 + ⋯ + a (r-1))]`, so `(r + 1) (n - r) ≤ a (n - 1) + ∑_{i<r} a i`.
-/

open Finset

namespace E876

/-- No term is the sum of a set of earlier terms (the empty sum included, so terms are positive). -/
def SeqSumFree (a : ℕ → ℕ) : Prop :=
  ∀ k (S : Finset ℕ), (∀ i ∈ S, i < k) → ∑ i ∈ S, a i ≠ a k

lemma SeqSumFree.pos {a : ℕ → ℕ} (h : SeqSumFree a) (k : ℕ) : 0 < a k := by
  have := h k ∅ (by simp)
  simp at this
  omega

theorem translates {a : ℕ → ℕ} (ha : StrictMono a) (hf : SeqSumFree a) {r n : ℕ} :
    (r + 1) * (n - r) ≤ a (n - 1) + ∑ i ∈ range r, a i := by
  set s : ℕ → ℕ := fun j ↦ ∑ i ∈ range j, a i with hs
  have hsmono : ∀ i j, i ≤ j → s j = s i + ∑ m ∈ Ico i j, a m := by
    intro i j hij
    simp only [hs]
    rw [← sum_range_add_sum_Ico _ hij]
  let f : ℕ × ℕ → ℕ := fun p ↦ a p.2 + s p.1
  have hinj : Set.InjOn f ↑(range (r + 1) ×ˢ Ico r n) := by
    rintro ⟨i, k⟩ hik ⟨j, l⟩ hjl hfe
    simp only [coe_product, coe_range, coe_Ico, Set.mem_prod, Set.mem_Iio, Set.mem_Ico] at hik hjl
    simp only [f] at hfe
    -- reduce to i ≤ j by symmetry
    have key : ∀ i k j l, i ≤ j → j < r + 1 → r ≤ l → l < n → r ≤ k →
        a k + s i = a l + s j → i = j ∧ k = l := by
      intro i k j l hij hj hl _ hk he
      rw [hsmono i j hij] at he
      rcases Nat.eq_or_lt_of_le hij with rfl | hlt
      · simp at he
        exact ⟨rfl, ha.injective he⟩
      · exfalso
        have hpos : 0 < ∑ m ∈ Ico i j, a m :=
          sum_pos (fun m _ ↦ hf.pos m) (nonempty_Ico.mpr hlt)
        have hak : a k = ∑ m ∈ insert l (Ico i j), a m := by
          have hl' : l ∉ Ico i j := by simp; omega
          rw [sum_insert hl']
          omega
        have hlk : l < k := ha.lt_iff_lt.mp (by omega)
        refine hf k _ ?_ hak.symm
        intro m hm
        simp only [mem_insert, mem_Ico] at hm
        omega
    rcases le_total i j with hij | hji
    · obtain ⟨h1, h2⟩ := key i k j l hij hjl.1 hjl.2.1 hjl.2.2 hik.2.1 hfe
      simp [h1, h2]
    · obtain ⟨h1, h2⟩ := key j l i k hji hik.1 hik.2.1 hik.2.2 hjl.2.1 hfe.symm
      simp [h1, h2]
  have hmaps : ∀ p ∈ range (r + 1) ×ˢ Ico r n, f p ∈ Icc 1 (a (n - 1) + s r) := by
    rintro ⟨j, k⟩ hp
    simp only [mem_product, mem_range, mem_Ico] at hp
    simp only [f, mem_Icc]
    refine ⟨by have := hf.pos k; omega, ?_⟩
    have h1 : a k ≤ a (n - 1) := ha.monotone (by omega)
    have h2 : s j ≤ s r := by rw [hsmono j r (by omega)]; omega
    omega
  have hcard := card_le_card_of_injOn f hmaps hinj
  simp only [card_product, card_range, Nat.card_Ico, Nat.card_Icc] at hcard
  simpa [hs] using hcard

end E876
