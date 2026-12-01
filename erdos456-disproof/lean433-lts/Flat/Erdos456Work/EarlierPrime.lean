import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433
import Flat.Erdos456Work.Sieve
import Flat.LeanLab.HeathBrown1985.Statements
import Flat.LeanLab.PNTPort.LargeSieve.Basic
import Flat.LeanLab.PNTPort.LargeSieve.Dual
import Flat.LeanLab.PNTPort.LargeSieve.Farey
import Flat.LeanLab.PNTPort.LargeSieve.Parseval
import Flat.LeanLab.PNTPort.LargeSieve.Multiplicative
import Flat.LeanLab.PNTPort.BV.Characters
import Flat.LeanLab.PNTPort.BV.Statements
import Flat.LeanLab.PNTPort.BV.Helpers
import Flat.LeanLab.PNTPort.BVMax.Grid
import Flat.LeanLab.PNTPort.BVMax.Primes
import Flat.LeanLab.PNTPort.StrongPNT.Auxiliary
import Flat.LeanLab.PNTPort.StrongPNT.MellinCalculus
import Flat.LeanLab.PNTPort.StrongPNT.Rectangle
import Flat.LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import Flat.LeanLab.PNTPort.StrongPNT.EulerMaclaurin
import Flat.LeanLab.PNTPort.StrongPNT.ZetaBounds
import Flat.LeanLab.PNTPort.StrongPNT.ZetaConj
import Flat.LeanLab.PNTPort.StrongPNT.Mathlib.Algebra.Notation.Support
import Flat.LeanLab.PNTPort.StrongPNT.SmoothExistence
import Flat.LeanLab.PNTPort.StrongPNT.MediumPNT
import Flat.LeanLab.PNTPort.PsiChi.SmoothedDirichlet
import Flat.LeanLab.PNTPort.PsiChi.Contour
import Flat.LeanLab.PNTPort.DirichletZF.ThreeFourOne
import Flat.LeanLab.PNTPort.StrongPNT.StrongPNT
import Flat.LeanLab.PNTPort.DirichletZF.Growth
import Flat.LeanLab.PNTPort.DirichletZF.LogDeriv
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFree
import Flat.LeanLab.PNTPort.DirichletZF.LogDerivStrip
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFreeReal
import Flat.LeanLab.PNTPort.DirichletZF.Page
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFreeAll
import Flat.LeanLab.PNTPort.DirichletZF.Exceptional
import Flat.LeanLab.PNTPort.PsiChi.Assembly
import Flat.LeanLab.PNTPort.DirichletZF.RealZero
import Flat.LeanLab.PNTPort.DirichletZF.SiegelSign
import Flat.LeanLab.PNTPort.DirichletZF.SiegelTaylor
import Flat.LeanLab.PNTPort.DirichletZF.SiegelG
import Flat.LeanLab.PNTPort.DirichletZF.SiegelBounds
import Flat.LeanLab.PNTPort.DirichletZF.Estermann
import Flat.LeanLab.PNTPort.DirichletZF.NearOne
import Flat.LeanLab.PNTPort.DirichletZF.SiegelPair
import Flat.LeanLab.PNTPort.DirichletZF.SiegelSigns
import Flat.LeanLab.PNTPort.DirichletZF.SiegelLift
import Flat.LeanLab.PNTPort.DirichletZF.Siegel
import Flat.LeanLab.PNTPort.PsiChi.ZeroHyp
import Flat.LeanLab.PNTPort.PsiChi.Unsmooth
import Flat.LeanLab.PNTPort.StrongPNT.Bridge
import Flat.LeanLab.PNTPort.PsiChi.Final
import Flat.LeanLab.PNTPort.PsiChi.SiegelWalfisz
import Flat.LeanLab.HeathBrown1985.Elementary
import Flat.LeanLab.HeathBrown1985.DivMoments
import Flat.LeanLab.PNTPort.BV.Assembly
import Flat.LeanLab.PNTPort.BV.Vaughan
import Flat.LeanLab.PNTPort.BV.Decomp
import Flat.LeanLab.PNTPort.BV.PolyaVinogradov
import Flat.LeanLab.PNTPort.BV.TypeI
import Flat.LeanLab.PNTPort.BV.S4Blocks
import Flat.LeanLab.PNTPort.BV.TypeIIAux
import Flat.LeanLab.PNTPort.LargeSieve.Bilinear
import Flat.LeanLab.PNTPort.Perron.Sinc
import Flat.LeanLab.PNTPort.Perron.Cutoff
import Flat.LeanLab.PNTPort.BV.Hyperbolic
import Flat.LeanLab.PNTPort.BV.TypeII
import Flat.LeanLab.PNTPort.BV.LCAux
import Flat.LeanLab.PNTPort.BV.LargeConductorProof
import Flat.LeanLab.PNTPort.BV.FromSW
import Flat.LeanLab.PNTPort.PsiChi.Unconditional
import Flat.LeanLab.PNTPort.BVMax.Uncond
import Flat.LeanLab.PNTPort.BVMax.PrimesUncond
import Flat.Erdos456Work.Goldfeld
import Flat.Erdos456Work.Reduction
import Flat.Erdos456Work.GoodSet

section

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta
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
end

end
