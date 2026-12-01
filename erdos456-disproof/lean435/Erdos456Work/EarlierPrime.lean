import Erdos456Work.GoodSet

/-! Opens that were in scope at the end of `Erdos456Work.Sieve` (from the ported sieve sections). -/
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta


-- ===== C5.P3e: the earlier-prime deletion

namespace Erdos456Final

open Finset Erdos456 Erdos456Goldfeld Erdos456Avg

lemma U_six_le : U 6 ≤ 6 := by
  have h23 : U (2 * 3) ≤ U 2 * U 3 := U_mul_le (by norm_num) (by norm_num)
  have hU2 : U 2 = u 2 := by unfold U; rw [Nat.prime_two.primeFactors, prod_singleton]
  have hU3 : U 3 = u 3 := by unfold U; rw [Nat.prime_three.primeFactors, prod_singleton]
  rw [hU2, hU3] at h23
  have : u 2 * u 3 = 21 / 4 := by unfold u; norm_num
  norm_num at h23; linarith

lemma F_le_U4 {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Erdos456TwoForm.F (a * b * c * d) ≤ U a * U b * U c * U d := by
  have h0 := Erdos456Avg.F_le_U (n := a * b * c * d) (by positivity)
  have h1 : U (a * b * c * d) ≤ U (a * b * c) * U d := U_mul_le (by positivity) hd
  have h2 : U (a * b * c) ≤ U (a * b) * U c := U_mul_le (by positivity) hc
  have h3 : U (a * b) ≤ U a * U b := U_mul_le ha hb
  have := U_nonneg a; have := U_nonneg b; have := U_nonneg c; have := U_nonneg d
  have : U (a * b * c) * U d ≤ U a * U b * U c * U d := by
    apply mul_le_mul_of_nonneg_right _ (U_nonneg d)
    calc U (a * b * c) ≤ U (a * b) * U c := h2
      _ ≤ U a * U b * U c := by gcongr
  exact h0.trans (h1.trans this)

/-- **Earlier-prime deletion.** `|E_b| ≤ 54 e^{216} U(b)² b X/(log W)² + b R₂(W)`. -/
theorem E_bound (b X W : ℕ) (hb : 1 ≤ b) (hW : 2 ≤ W) :
    ((Eset b X).card : ℝ) ≤ 54 * Real.exp 216 * U b ^ 2 * b * X / Real.log W ^ 2 +
      b * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W) := by
  classical
  set R2 : ℝ := (W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W with hR2
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlW : 0 < Real.log W := Real.log_pos (by linarith)
  have hsub : Eset b X ⊆ (Ico 1 b).biUnion
      (fun i ↦ (range X).filter (fun n ↦ (i * n + 1).Prime ∧ (b * n + 1).Prime)) := by
    intro n hn
    simp only [Eset, Gset, Qset, mem_filter, mem_range] at hn
    obtain ⟨⟨⟨hnX, _, hp⟩, _⟩, i, hi, hib, hip⟩ := hn
    exact mem_biUnion.mpr ⟨i, mem_Ico.mpr ⟨hi, hib⟩, mem_filter.mpr ⟨mem_range.mpr hnX, hip, hp⟩⟩
  have hcard : ((Eset b X).card : ℝ) ≤ ∑ i ∈ Ico 1 b,
      (((range X).filter (fun n ↦ (i * n + 1).Prime ∧ (b * n + 1).Prime)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  refine hcard.trans ?_
  have hpt : ∀ i ∈ Ico 1 b, (((range X).filter (fun n ↦ (i * n + 1).Prime ∧ (b * n + 1).Prime)).card : ℝ) ≤
      (3 / 2) * (18 * U b ^ 2 * (U i ^ 4 + U (b - i) ^ 4)) * X / Real.log W ^ 2 + R2 := by
    intro i hi
    obtain ⟨hi1, hib⟩ := mem_Ico.mp hi
    have h := Erdos456TwoForm.two_form_bound i b X W (6 * i * b * (b - i)) ⟨i * b * (b - i), by ring⟩
      (by have : b - i ≠ 0 := by omega
          positivity) ⟨6, by ring⟩ hi1 hib hW
    have hF := F_le_U4 (a := 6) (b := i) (c := b) (d := b - i) (by norm_num) (by omega) (by omega) (by omega)
    have hF0 : 0 ≤ Erdos456TwoForm.F (6 * i * b * (b - i)) :=
      (Erdos456TwoForm.F_pos (by have : b - i ≠ 0 := by omega
                                 positivity)).le
    have hUi := U_nonneg i; have hUb := U_nonneg b; have hUbi := U_nonneg (b - i)
    have hF2 : Erdos456TwoForm.F (6 * i * b * (b - i)) ^ 2 ≤ 18 * U b ^ 2 * (U i ^ 4 + U (b - i) ^ 4) := by
      have h6 := U_six_le
      calc Erdos456TwoForm.F (6 * i * b * (b - i)) ^ 2 ≤ (U 6 * U i * U b * U (b - i)) ^ 2 :=
            pow_le_pow_left₀ hF0 hF 2
        _ ≤ (6 * U i * U b * U (b - i)) ^ 2 := by
            have := U_nonneg 6
            gcongr
        _ = 36 * U b ^ 2 * (U i ^ 2 * U (b - i) ^ 2) := by ring
        _ ≤ 36 * U b ^ 2 * ((U i ^ 4 + U (b - i) ^ 4) / 2) := by
            gcongr; nlinarith [sq_nonneg (U i ^ 2 - U (b - i) ^ 2)]
        _ = 18 * U b ^ 2 * (U i ^ 4 + U (b - i) ^ 4) := by ring
    refine h.trans ?_
    have : (3 / 2) * Erdos456TwoForm.F (6 * i * b * (b - i)) ^ 2 * X / Real.log W ^ 2 ≤
        (3 / 2) * (18 * U b ^ 2 * (U i ^ 4 + U (b - i) ^ 4)) * X / Real.log W ^ 2 := by gcongr
    rw [hR2]; linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hs1 : ∑ i ∈ Ico 1 b, U i ^ 4 ≤ Real.exp 216 * b := by
    have := sum_U_pow_le b 4
    norm_num at this
    refine le_trans ?_ this
    exact sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by simp only [mem_Ico, mem_Icc] at hi ⊢; omega)
      (fun i _ _ ↦ by have := U_nonneg i; positivity)
  have hs2 : ∑ i ∈ Ico 1 b, U (b - i) ^ 4 ≤ Real.exp 216 * b := by
    have := sum_U_pow_le b 4
    norm_num at this
    refine le_trans ?_ this
    rw [← sum_image (f := fun j ↦ U j ^ 4) (s := Ico 1 b) (g := fun i ↦ b - i)
      (fun x hx y hy h ↦ by simp only [coe_Ico, Set.mem_Ico] at hx hy; simp only at h; omega)]
    exact sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        simp only [mem_Ico, mem_Icc] at hi ⊢; omega)
      (fun i _ _ ↦ by have := U_nonneg i; positivity)
  have hsum : ∑ i ∈ Ico 1 b, (3 / 2) * (18 * U b ^ 2 * (U i ^ 4 + U (b - i) ^ 4)) * X / Real.log W ^ 2 =
      27 * U b ^ 2 * X / Real.log W ^ 2 * (∑ i ∈ Ico 1 b, U i ^ 4 + ∑ i ∈ Ico 1 b, U (b - i) ^ 4) := by
    rw [← sum_add_distrib, mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [hsum]
  have hc0 : 0 ≤ 27 * U b ^ 2 * X / Real.log W ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (_root_.add_le_add hs1 hs2) hc0
  have hR0 : 0 ≤ R2 := by
    rw [hR2]; have : 0 ≤ Real.log ((W : ℝ) ^ 4) := Real.log_nonneg (one_le_pow₀ (by linarith))
    positivity
  have h2 : ((b - 1 : ℕ) : ℝ) * R2 ≤ b * R2 := by
    apply mul_le_mul_of_nonneg_right _ hR0; exact_mod_cast Nat.sub_le b 1
  have e : 27 * U b ^ 2 * X / Real.log W ^ 2 * (Real.exp 216 * b + Real.exp 216 * b) =
      54 * Real.exp 216 * U b ^ 2 * b * X / Real.log W ^ 2 := by ring
  linarith

end Erdos456Final

#print axioms Erdos456Final.E_bound
