import Erdos456Work.AlgebraHelpers

/-! Opens that were in scope at the end of `Erdos456Work.Sieve` (from the ported sieve sections). -/
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta


-- ===== C5.P3m: remainder bounds

namespace Erdos456Final

lemma rem_le (X W B rX : ℝ) (hX : 1 ≤ X) (hW2 : 2 ≤ W) (hWX : W ≤ X ^ (1 / 40 : ℝ)) (hB0 : 0 ≤ B)
    (hB : B ≤ 1 + Real.log X) (hrX1 : 1 ≤ rX) (hrX : rX ≤ X ^ (1 / 2 : ℝ)) :
    B * B * (W ^ 4 * (1 + Real.log (W ^ 4)) ^ 6 + W) ≤ 3 * (1 + Real.log X) ^ 12 * X ^ (3 / 4 : ℝ) ∧
    54 * Real.exp 12 * B * (Real.exp 12 * rX) / Real.log W ^ 2 +
        B * (rX * (W ^ 4 * (1 + Real.log (W ^ 4)) ^ 6 + (W + 1))) ≤
      (216 * Real.exp 24 + 3) * (1 + Real.log X) ^ 12 * X ^ (3 / 4 : ℝ) ∧
    B * B * (W ^ 6 * (1 + Real.log (W ^ 6)) ^ 9 + (W + 1)) * (rX * (1 + Real.log rX)) ≤
      3 * (1 + Real.log X) ^ 12 * X ^ (3 / 4 : ℝ) := by
  set L := Real.log X with hL
  set r := X ^ (1 / 40 : ℝ) with hr
  have hX0 : 0 < X := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hX
  have hr2 : 2 ≤ r := hW2.trans hWX
  have hr1 : 1 ≤ r := by linarith
  have hrpow : ∀ k : ℕ, r ^ k = X ^ ((k : ℝ) / 40) := by
    intro k; rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; ring_nf
  have hX40 : X = r ^ 40 := by rw [hrpow]; norm_num
  have hX34 : X ^ (3 / 4 : ℝ) = r ^ 30 := by rw [hrpow]; norm_num
  have hX12 : X ^ (1 / 2 : ℝ) = r ^ 20 := by rw [hrpow]; norm_num
  rw [hX34]
  rw [hX12] at hrX
  have hA1 : 1 ≤ 1 + L := by linarith
  have hlog4 : Real.log (W ^ 4) ≤ L := by
    apply Real.log_le_log (by positivity)
    rw [hX40]; calc W ^ 4 ≤ r ^ 4 := by gcongr
      _ ≤ r ^ 40 := pow_le_pow_right₀ hr1 (by norm_num)
  have hlog6 : Real.log (W ^ 6) ≤ L := by
    apply Real.log_le_log (by positivity)
    rw [hX40]; calc W ^ 6 ≤ r ^ 6 := by gcongr
      _ ≤ r ^ 40 := pow_le_pow_right₀ hr1 (by norm_num)
  have hlogr : Real.log rX ≤ L := by
    apply Real.log_le_log (by linarith)
    rw [hX40]; calc rX ≤ r ^ 20 := hrX
      _ ≤ r ^ 40 := pow_le_pow_right₀ hr1 (by norm_num)
  have hl4 : 0 ≤ Real.log (W ^ 4) := Real.log_nonneg (one_le_pow₀ (by linarith))
  have hl6 : 0 ≤ Real.log (W ^ 6) := Real.log_nonneg (one_le_pow₀ (by linarith))
  have hlr : 0 ≤ Real.log rX := Real.log_nonneg hrX1
  have hR2 : W ^ 4 * (1 + Real.log (W ^ 4)) ^ 6 + W ≤ 2 * r ^ 4 * (1 + L) ^ 6 := by
    have h1 : W ^ 4 ≤ r ^ 4 := by gcongr
    have h2 : (1 + Real.log (W ^ 4)) ^ 6 ≤ (1 + L) ^ 6 := by gcongr
    have h3 : W ≤ r ^ 4 := by
      calc W ≤ r := hWX
        _ ≤ r ^ 4 := le_self_pow₀ hr1 (by norm_num)
    have h4 : 1 ≤ (1 + L) ^ 6 := one_le_pow₀ hA1
    have h5 : W ^ 4 * (1 + Real.log (W ^ 4)) ^ 6 ≤ r ^ 4 * (1 + L) ^ 6 := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ r by linarith) 4]
  have hR3 : W ^ 6 * (1 + Real.log (W ^ 6)) ^ 9 + (W + 1) ≤ 3 * r ^ 6 * (1 + L) ^ 9 := by
    have h1 : W ^ 6 ≤ r ^ 6 := by gcongr
    have h2 : (1 + Real.log (W ^ 6)) ^ 9 ≤ (1 + L) ^ 9 := by gcongr
    have h3 : W + 1 ≤ 2 * r ^ 6 := by
      have : r ≤ r ^ 6 := le_self_pow₀ hr1 (by norm_num)
      linarith
    have h4 : 1 ≤ (1 + L) ^ 9 := one_le_pow₀ hA1
    have h5 : W ^ 6 * (1 + Real.log (W ^ 6)) ^ 9 ≤ r ^ 6 * (1 + L) ^ 9 := mul_le_mul h1 h2 (by positivity) (by positivity)
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ r by linarith) 6]
  have hpowA : ∀ k : ℕ, k ≤ 12 → (1 + L) ^ k ≤ (1 + L) ^ 12 := fun k hk ↦ pow_le_pow_right₀ hA1 hk
  have hpowr : ∀ k : ℕ, k ≤ 30 → r ^ k ≤ r ^ 30 := fun k hk ↦ pow_le_pow_right₀ hr1 hk
  have hBB : B * B ≤ (1 + L) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc B * B * (W ^ 4 * (1 + Real.log (W ^ 4)) ^ 6 + W) ≤ (1 + L) ^ 2 * (2 * r ^ 4 * (1 + L) ^ 6) :=
          mul_le_mul hBB hR2 (by positivity) (by positivity)
      _ = 2 * ((1 + L) ^ 8 * r ^ 4) := by ring
      _ ≤ 3 * ((1 + L) ^ 12 * r ^ 30) := by
          have h8 := mul_le_mul (hpowA 8 (by norm_num)) (hpowr 4 (by norm_num)) (by positivity) (by positivity)
          have h0 : 0 ≤ (1 + L) ^ 12 * r ^ 30 := by positivity
          linarith
      _ = 3 * (1 + L) ^ 12 * r ^ 30 := by ring
  · have hlW : Real.log 2 ≤ Real.log W := Real.log_le_log (by norm_num) hW2
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; norm_num at this; linarith
    have hlW2 : (1 / 4 : ℝ) ≤ Real.log W ^ 2 := by
      have h : (1 / 2 : ℝ) ≤ Real.log W := by linarith
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ Real.log W ^ 2 := by gcongr
    have h1 : 54 * Real.exp 12 * B * (Real.exp 12 * rX) / Real.log W ^ 2 ≤
        216 * Real.exp 24 * ((1 + L) * r ^ 20) := by
      rw [div_le_iff₀ (by linarith)]
      have e : Real.exp 24 = Real.exp 12 * Real.exp 12 := by rw [← Real.exp_add]; norm_num
      have : B * rX ≤ (1 + L) * r ^ 20 := mul_le_mul hB hrX (by linarith) (by linarith)
      have he := Real.exp_pos 12
      rw [e]
      have hE2 : 0 < Real.exp 12 * Real.exp 12 := mul_pos he he
      have hq : 0 ≤ (1 + L) * r ^ 20 := by positivity
      calc 54 * Real.exp 12 * B * (Real.exp 12 * rX) = 54 * (Real.exp 12 * Real.exp 12) * (B * rX) := by ring
        _ ≤ 54 * (Real.exp 12 * Real.exp 12) * ((1 + L) * r ^ 20) := by gcongr
        _ = 216 * (Real.exp 12 * Real.exp 12) * ((1 + L) * r ^ 20) * (1 / 4) := by ring
        _ ≤ 216 * (Real.exp 12 * Real.exp 12) * ((1 + L) * r ^ 20) * Real.log W ^ 2 := by gcongr
    have h2 : B * (rX * (W ^ 4 * (1 + Real.log (W ^ 4)) ^ 6 + (W + 1))) ≤
        3 * ((1 + L) ^ 7 * r ^ 24) := by
      have hR2' : W ^ 4 * (1 + Real.log (W ^ 4)) ^ 6 + (W + 1) ≤ 3 * r ^ 4 * (1 + L) ^ 6 := by
        have : 1 ≤ r ^ 4 * (1 + L) ^ 6 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (one_le_pow₀ hA1)
        linarith
      calc B * (rX * (W ^ 4 * (1 + Real.log (W ^ 4)) ^ 6 + (W + 1))) ≤
            (1 + L) * (r ^ 20 * (3 * r ^ 4 * (1 + L) ^ 6)) := by gcongr
        _ = 3 * ((1 + L) ^ 7 * r ^ 24) := by ring
    have h3 : (1 + L) * r ^ 20 ≤ (1 + L) ^ 12 * r ^ 30 :=
      mul_le_mul (le_self_pow₀ hA1 (by norm_num)) (hpowr 20 (by norm_num)) (by positivity) (by positivity)
    have h4 : (1 + L) ^ 7 * r ^ 24 ≤ (1 + L) ^ 12 * r ^ 30 :=
      mul_le_mul (hpowA 7 (by norm_num)) (hpowr 24 (by norm_num)) (by positivity) (by positivity)
    have he : 0 ≤ 216 * Real.exp 24 := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 he
    have e : (216 * Real.exp 24 + 3) * (1 + L) ^ 12 * r ^ 30 =
        216 * Real.exp 24 * ((1 + L) ^ 12 * r ^ 30) + 3 * ((1 + L) ^ 12 * r ^ 30) := by ring
    rw [e]
    linarith
  · calc B * B * (W ^ 6 * (1 + Real.log (W ^ 6)) ^ 9 + (W + 1)) * (rX * (1 + Real.log rX))
        ≤ (1 + L) ^ 2 * (3 * r ^ 6 * (1 + L) ^ 9) * (r ^ 20 * (1 + L)) := by
          gcongr
      _ = 3 * ((1 + L) ^ 12 * r ^ 26) := by ring
      _ ≤ 3 * ((1 + L) ^ 12 * r ^ 30) := by
          have := hpowr 26 (by norm_num)
          gcongr
      _ = 3 * (1 + L) ^ 12 * r ^ 30 := by ring

end Erdos456Final

#print axioms Erdos456Final.rem_le
