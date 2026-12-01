import Erdos456Work.Irregular

/-! Opens that were in scope at the end of `Erdos456Work.Sieve` (from the ported sieve sections). -/
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta


-- ===== C5.P3g: witness deletion, inner b-sum

namespace Erdos456Final

open Finset Erdos456 Erdos456Goldfeld Erdos456Avg Erdos456Mertens

lemma U_prime_eq {p : ℕ} (hp : p.Prime) : U p = u p := by
  unfold U; rw [hp.primeFactors, prod_singleton]

lemma U_thirty_le : U 30 ≤ 7 := by
  have h1 : U (2 * 15) ≤ U 2 * U 15 := U_mul_le (by norm_num) (by norm_num)
  have h2 : U (3 * 5) ≤ U 3 * U 5 := U_mul_le (by norm_num) (by norm_num)
  rw [U_prime_eq Nat.prime_two] at h1
  rw [U_prime_eq Nat.prime_three, U_prime_eq (by norm_num : Nat.Prime 5)] at h2
  have hu2 : u 2 = 3 := by unfold u; norm_num
  have hu3 : u 3 = 7 / 4 := by unfold u; norm_num
  have hu5 : u 5 = 21 / 16 := by unfold u; norm_num
  rw [hu2] at h1; rw [hu3, hu5] at h2
  norm_num at h1 h2
  nlinarith [U_nonneg 15]

/-- Three-form count. -/
def cnt3 (a c X' : ℕ) : ℕ := ((range X').filter (fun x ↦ x.Prime ∧ (a * x + 1).Prime ∧ (c * x + 1).Prime)).card

/-- **Inner b-sum.** -/
theorem bsum_bound (M1 : ℝ) (hM1 : 1 ≤ M1) (B s g d u X W : ℕ) (hs : s = g * d) (hg : 1 ≤ g)
    (hd : 1 ≤ d) (hu : 1 ≤ u) (hUs : U s ≤ M1) (hW : 2 ≤ W) (y : ℝ) (hy : 3 ≤ y)
    (hlog : Real.log ((B * d : ℕ) : ℝ) ≤ y) :
    ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m d < b * d), (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) ≤
      (5 / 2) * (343 / 2) * M1 ^ 9 * U u ^ 3 *
          (Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832) + Real.exp (5832 * S ⌊y⌋₊))) *
          ((X : ℝ) / s + 1) / Real.log W ^ 3 +
        B * ((W : ℝ) ^ 6 * (1 + Real.log ((W : ℝ) ^ 6)) ^ 9 + (W + 1)) := by
  classical
  set R3 : ℝ := (W : ℝ) ^ 6 * (1 + Real.log ((W : ℝ) ^ 6)) ^ 9 + (W + 1) with hR3
  set Xs : ℝ := (X : ℝ) / s + 1 with hXs
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlW : 0 < Real.log W := Real.log_pos (by linarith)
  have hs0 : 1 ≤ s := by rw [hs]; nlinarith
  have hmd : 1 ≤ m d := Erdos456StepC.one_le_m hd
  have hUg : U g ≤ M1 := (U_mono_dvd ⟨d, hs⟩ (by omega)).trans hUs
  have hUd : U d ≤ M1 := (U_mono_dvd ⟨g, by rw [hs]; ring⟩ (by omega)).trans hUs
  have hR0 : 0 ≤ R3 := by
    rw [hR3]; have : 0 ≤ Real.log ((W : ℝ) ^ 6) := Real.log_nonneg (one_le_pow₀ (by linarith))
    positivity
  have hXs0 : 0 ≤ Xs := by positivity
  have hK : ((X / s + 1 : ℕ) : ℝ) ≤ Xs := by
    rw [hXs]; push_cast
    have hs0' : (0 : ℝ) < s := by exact_mod_cast hs0
    have : ((X / s : ℕ) : ℝ) ≤ (X : ℝ) / s := by
      rw [le_div_iff₀ hs0']; exact_mod_cast Nat.div_mul_le_self X s
    linarith
  -- pointwise three-form bound
  have hpt : ∀ b ∈ (Icc 1 B).filter (fun b ↦ u * m d < b * d), (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) ≤
      (5 / 2) * (343 / 2 * M1 ^ 9 * U u ^ 3 * (U b ^ 6 + U (b * d - u) ^ 6)) * Xs / Real.log W ^ 3 + R3 := by
    intro b hb
    obtain ⟨hbI, hcond⟩ := mem_filter.mp hb
    have hb1 : 1 ≤ b := (mem_Icc.mp hbI).1
    have hud : u < b * d := lt_of_le_of_lt (Nat.le_mul_of_pos_right u hmd) hcond
    have hac : g * u < b * s := by rw [hs]; nlinarith
    have hdiff : b * s - g * u = g * (b * d - u) := by
      rw [hs, Nat.mul_sub]; ring_nf
    have hE0 : 30 * (g * u) * (b * s) * (b * s - g * u) ≠ 0 := by
      have : b * s - g * u ≠ 0 := by omega
      positivity
    have h3 := Erdos456ThreeForm.three_form_bound (g * u) (b * s) (X / s + 1) W
      (30 * (g * u) * (b * s) * (b * s - g * u)) ⟨(g * u) * (b * s) * (b * s - g * u), by ring⟩ hE0
      ⟨30, by ring⟩ (by nlinarith) hac hW
    have hF := F_le_U4 (a := 30) (b := g * u) (c := b * s) (d := b * s - g * u) (by norm_num)
      (by positivity) (by positivity) (by omega)
    have hF0 : 0 ≤ Erdos456TwoForm.F (30 * (g * u) * (b * s) * (b * s - g * u)) :=
      (Erdos456TwoForm.F_pos hE0).le
    have hUu := U_nonneg u; have hUb := U_nonneg b; have hUv := U_nonneg (b * d - u)
    have hUgu : U (g * u) ≤ M1 * U u :=
      (U_mul_le (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right hUg hUu)
    have hUbs : U (b * s) ≤ M1 * U b := by
      calc U (b * s) ≤ U b * U s := U_mul_le (by omega) (by omega)
        _ ≤ U b * M1 := mul_le_mul_of_nonneg_left hUs hUb
        _ = M1 * U b := by ring
    have hUdiff : U (b * s - g * u) ≤ M1 * U (b * d - u) := by
      rw [hdiff]
      calc U (g * (b * d - u)) ≤ U g * U (b * d - u) := U_mul_le (by omega) (by omega)
        _ ≤ M1 * U (b * d - u) := mul_le_mul_of_nonneg_right hUg hUv
    have hFb : Erdos456TwoForm.F (30 * (g * u) * (b * s) * (b * s - g * u)) ≤
        7 * M1 ^ 3 * (U u * U b * U (b * d - u)) := by
      have h30 := U_thirty_le
      have := U_nonneg 30; have := U_nonneg (g * u); have := U_nonneg (b * s)
      have := U_nonneg (b * s - g * u)
      have hM0 : 0 ≤ M1 := by linarith
      calc Erdos456TwoForm.F (30 * (g * u) * (b * s) * (b * s - g * u))
          ≤ U 30 * U (g * u) * U (b * s) * U (b * s - g * u) := hF
        _ ≤ 7 * (M1 * U u) * (M1 * U b) * (M1 * U (b * d - u)) := by gcongr
        _ = 7 * M1 ^ 3 * (U u * U b * U (b * d - u)) := by ring
    have hF3 : Erdos456TwoForm.F (30 * (g * u) * (b * s) * (b * s - g * u)) ^ 3 ≤
        343 / 2 * M1 ^ 9 * U u ^ 3 * (U b ^ 6 + U (b * d - u) ^ 6) := by
      calc Erdos456TwoForm.F (30 * (g * u) * (b * s) * (b * s - g * u)) ^ 3
          ≤ (7 * M1 ^ 3 * (U u * U b * U (b * d - u))) ^ 3 := pow_le_pow_left₀ hF0 hFb 3
        _ = 343 * M1 ^ 9 * U u ^ 3 * (U b ^ 3 * U (b * d - u) ^ 3) := by ring
        _ ≤ 343 * M1 ^ 9 * U u ^ 3 * ((U b ^ 6 + U (b * d - u) ^ 6) / 2) := by
            gcongr; nlinarith [sq_nonneg (U b ^ 3 - U (b * d - u) ^ 3)]
        _ = 343 / 2 * M1 ^ 9 * U u ^ 3 * (U b ^ 6 + U (b * d - u) ^ 6) := by ring
    unfold cnt3
    refine h3.trans ?_
    have : (5 / 2) * Erdos456TwoForm.F (30 * (g * u) * (b * s) * (b * s - g * u)) ^ 3 *
        ((X / s + 1 : ℕ) : ℝ) / Real.log W ^ 3 ≤
        (5 / 2) * (343 / 2 * M1 ^ 9 * U u ^ 3 * (U b ^ 6 + U (b * d - u) ^ 6)) * Xs / Real.log W ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      gcongr
    rw [hR3]; linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  -- b-sum of U(b)^6 + U(bd−u)^6
  have hs6 : ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m d < b * d), (U b ^ 6 + U (b * d - u) ^ 6) ≤
      Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832) + Real.exp (5832 * S ⌊y⌋₊)) := by
    rw [sum_add_distrib]
    apply _root_.add_le_add
    · have := sum_U_pow_le B 6
      norm_num at this
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun b _ _ ↦ by have := U_nonneg b; positivity)).trans this
    · have hap := ap_mean 6 d u B hd y hy hlog
      norm_num at hap
      have hsub : (Icc 1 B).filter (fun b ↦ u * m d < b * d) ⊆ (Icc 1 B).filter (fun b ↦ u < b * d) := by
        intro b hb
        simp only [mem_filter] at hb ⊢
        exact ⟨hb.1, lt_of_le_of_lt (Nat.le_mul_of_pos_right u hmd) hb.2⟩
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ ↦ by have := U_nonneg (b * d - u); positivity)).trans ?_
      refine hap.trans ?_
      have hUd6 : U d ^ 6 ≤ M1 ^ 6 := pow_le_pow_left₀ (U_nonneg d) hUd 6
      gcongr
  have hcard : (((Icc 1 B).filter (fun b ↦ u * m d < b * d)).card : ℝ) ≤ B := by
    have := card_le_card (filter_subset (fun b ↦ u * m d < b * d) (Icc 1 B))
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  have hcoef : 0 ≤ (5 / 2) * (343 / 2 * M1 ^ 9 * U u ^ 3) * Xs / Real.log W ^ 3 := by
    have := U_nonneg u; have : 0 ≤ M1 := by linarith
    positivity
  have e : ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m d < b * d),
      (5 / 2) * (343 / 2 * M1 ^ 9 * U u ^ 3 * (U b ^ 6 + U (b * d - u) ^ 6)) * Xs / Real.log W ^ 3 =
      (5 / 2) * (343 / 2 * M1 ^ 9 * U u ^ 3) * Xs / Real.log W ^ 3 *
        ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m d < b * d), (U b ^ 6 + U (b * d - u) ^ 6) := by
    rw [mul_sum]; apply sum_congr rfl; intro b _; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hs6 hcoef
  have h2 := mul_le_mul_of_nonneg_right hcard hR0
  have e2 : (5 / 2) * (343 / 2 * M1 ^ 9 * U u ^ 3) * Xs / Real.log W ^ 3 *
      (Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832) + Real.exp (5832 * S ⌊y⌋₊))) =
      (5 / 2) * (343 / 2) * M1 ^ 9 * U u ^ 3 *
        (Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832) + Real.exp (5832 * S ⌊y⌋₊))) *
        Xs / Real.log W ^ 3 := by ring
  linarith

end Erdos456Final

#print axioms Erdos456Final.bsum_bound
