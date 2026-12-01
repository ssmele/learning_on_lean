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
import Flat.Erdos456Work.EarlierPrime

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
theorem I_bound (M0 M1 : ℝ) (hM1 : 0 < M1) (b X W : ℕ) (hb : 1 ≤ b) (hW : 2 ≤ W) :
    ((Iset M0 M1 b X).card : ℝ) ≤
      54 * U b ^ 2 * (X * ((∑ s ∈ Icc 1 (Nat.sqrt X), U s ^ 3 / s) / M1 +
          M1 ^ 2 * ∑ s ∈ (Icc 1 (Nat.sqrt X)).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s) +
        Real.exp 12 * Nat.sqrt X) / Real.log W ^ 2 +
      Nat.sqrt X * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + (W + 1)) := by
  classical
  set R2 : ℝ := (W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + (W + 1) with hR2
  set rX := Nat.sqrt X
  set Irr := (Icc 1 rX).filter (fun s ↦ ¬ Reg M0 M1 s) with hIrr
  set T := Irr.sigma (fun s ↦ (range (X / s + 1)).filter (fun P ↦ P.Prime ∧ (b * s * P + 1).Prime))
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlW : 0 < Real.log W := Real.log_pos (by linarith)

  have hinj : (Iset M0 M1 b X).card ≤ T.card := by
    apply card_le_card_of_injOn (fun n ↦ (⟨sn n, Pn n⟩ : Σ _ : ℕ, ℕ))
    · intro n hn
      simp only [Iset, coe_filter, Set.mem_setOf_eq] at hn
      obtain ⟨hG, hirr⟩ := hn
      obtain ⟨hn2, hPp, hns, hs0, hPX, hbs, hnX, hss⟩ := G_structure hb hG
      have hpr : (b * n + 1).Prime := by
        simp only [Gset, Qset, mem_filter] at hG; exact hG.1.2.2
      simp only [T, coe_sigma, Set.mem_sigma_iff, hIrr, coe_filter, mem_Icc, Set.mem_setOf_eq, mem_range]
      refine ⟨⟨⟨hs0, Nat.le_sqrt.mpr hss.le⟩, hirr⟩, ?_, hPp, ?_⟩
      · have : Pn n * sn n < X := by rw [Pn, sn, ← hns]; exact hnX
        have : Pn n ≤ X / sn n := (Nat.le_div_iff_mul_le hs0).mpr this.le
        omega
      · have e : b * sn n * Pn n = b * n := by
          rw [Pn, sn, mul_assoc, mul_comm (n / Erdos456D.Pmax n), ← hns]
        rw [e]; exact hpr
    · intro n hn n' hn' h
      simp only [Sigma.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have h2' : Pn n = Pn n' := eq_of_heq h2
      simp only [Iset, coe_filter, Set.mem_setOf_eq] at hn hn'
      have e1 := (G_structure hb hn.1).2.2.1
      have e2 := (G_structure hb hn'.1).2.2.1
      simp only [Pn, sn] at h1 h2'
      rw [e1, e2, h1, h2']
  rw [card_sigma] at hinj
  have hcard : ((Iset M0 M1 b X).card : ℝ) ≤
      ∑ s ∈ Irr, (((range (X / s + 1)).filter (fun P ↦ P.Prime ∧ (b * s * P + 1).Prime)).card : ℝ) := by
    exact_mod_cast hinj
  refine hcard.trans ?_
  have hpt : ∀ s ∈ Irr, (((range (X / s + 1)).filter (fun P ↦ P.Prime ∧ (b * s * P + 1).Prime)).card : ℝ) ≤
      54 * U b ^ 2 * (U s ^ 2 * ((X : ℝ) / s + 1)) / Real.log W ^ 2 + R2 := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp (mem_filter.mp hs).1).1
    have h := Erdos456XForm.x_form_bound (b * s) (X / s + 1) W (6 * (b * s)) (dvd_mul_right 6 _)
      (by positivity) (dvd_mul_left _ 6) (Nat.one_le_iff_ne_zero.mpr (by positivity)) hW
    have hF : Erdos456TwoForm.F (6 * (b * s)) ≤ 6 * U b * U s := by
      have h0 := Erdos456Avg.F_le_U (n := 6 * (b * s)) (by positivity)
      have h1 : U (6 * (b * s)) ≤ U 6 * U (b * s) := U_mul_le (by norm_num) (by positivity)
      have h2 : U (b * s) ≤ U b * U s := U_mul_le (by omega) (by omega)
      have h6 := U_six_le
      have := U_nonneg 6; have := U_nonneg b; have := U_nonneg s
      have h3 : U 6 * U (b * s) ≤ 6 * (U b * U s) := mul_le_mul h6 h2 (U_nonneg _) (by norm_num)
      have e : 6 * (U b * U s) = 6 * U b * U s := by ring
      exact (show Erdos456TwoForm.F (6 * (b * s)) ≤ U (6 * (b * s)) from h0).trans
        (h1.trans (h3.trans e.le))
    have hF0 : 0 ≤ Erdos456TwoForm.F (6 * (b * s)) := (Erdos456TwoForm.F_pos (by positivity)).le
    have hF2 : Erdos456TwoForm.F (6 * (b * s)) ^ 2 ≤ 36 * U b ^ 2 * U s ^ 2 := by
      calc Erdos456TwoForm.F (6 * (b * s)) ^ 2 ≤ (6 * U b * U s) ^ 2 := pow_le_pow_left₀ hF0 hF 2
        _ = 36 * U b ^ 2 * U s ^ 2 := by ring
    have hK : ((X / s + 1 : ℕ) : ℝ) ≤ (X : ℝ) / s + 1 := by
      push_cast
      have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
      have : ((X / s : ℕ) : ℝ) ≤ (X : ℝ) / s := by
        rw [le_div_iff₀ hs0]; exact_mod_cast Nat.div_mul_le_self X s
      linarith
    refine h.trans ?_
    have : (3 / 2) * Erdos456TwoForm.F (6 * (b * s)) ^ 2 * ((X / s + 1 : ℕ) : ℝ) / Real.log W ^ 2 ≤
        54 * U b ^ 2 * (U s ^ 2 * ((X : ℝ) / s + 1)) / Real.log W ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc (3 / 2) * Erdos456TwoForm.F (6 * (b * s)) ^ 2 * ((X / s + 1 : ℕ) : ℝ)
          ≤ (3 / 2) * (36 * U b ^ 2 * U s ^ 2) * ((X : ℝ) / s + 1) := by gcongr
        _ = 54 * U b ^ 2 * (U s ^ 2 * ((X : ℝ) / s + 1)) := by ring
    rw [hR2]; push_cast at this ⊢; linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum]

  have hirr : ∀ s ∈ Irr, U s ^ 2 * ((X : ℝ) / s + 1) ≤
      X * (U s ^ 3 / s / M1 + M1 ^ 2 * (if M0 < Erdos456E.Phi s then 1 / (s : ℝ) else 0)) + U s ^ 2 := by
    intro s hs
    obtain ⟨hsI, hnr⟩ := mem_filter.mp hs
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (mem_Icc.mp hsI).1
    have hU0 := U_nonneg s
    have hX0 : (0 : ℝ) ≤ X := by positivity
    have key : U s ^ 2 / s ≤ U s ^ 3 / s / M1 + M1 ^ 2 * (if M0 < Erdos456E.Phi s then 1 / (s : ℝ) else 0) := by
      by_cases hU : M1 < U s
      · have h1 : U s ^ 2 / s ≤ U s ^ 3 / s / M1 := by
          rw [div_div, div_le_div_iff₀ hs0 (by positivity)]
          have : U s ^ 2 * (s * M1) ≤ U s ^ 3 * s := by
            have := mul_le_mul_of_nonneg_left hU.le (show 0 ≤ U s ^ 2 * s by positivity)
            nlinarith
          linarith
        have h2 : 0 ≤ M1 ^ 2 * (if M0 < Erdos456E.Phi s then 1 / (s : ℝ) else 0) := by
          split_ifs <;> positivity
        linarith
      · push_neg at hU
        have hΦ : M0 < Erdos456E.Phi s := by
          by_contra h; push_neg at h; exact hnr ⟨h, hU⟩
        rw [if_pos hΦ]
        have h1 : U s ^ 2 / s ≤ M1 ^ 2 * (1 / s) := by
          rw [mul_one_div]; gcongr
        have h2 : 0 ≤ U s ^ 3 / s / M1 := by positivity
        linarith
    calc U s ^ 2 * ((X : ℝ) / s + 1) = X * (U s ^ 2 / s) + U s ^ 2 := by field_simp
      _ ≤ X * (U s ^ 3 / s / M1 + M1 ^ 2 * (if M0 < Erdos456E.Phi s then 1 / (s : ℝ) else 0)) + U s ^ 2 := by
          gcongr
  have hsum1 := sum_le_sum hirr
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_filter] at hsum1

  have hA : ∑ s ∈ Irr, U s ^ 3 / s ≤ ∑ s ∈ Icc 1 rX, U s ^ 3 / s :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s _ _ ↦ by have := U_nonneg s; positivity)
  have hB : ∑ s ∈ Irr.filter (fun s ↦ M0 < Erdos456E.Phi s), 1 / (s : ℝ) ≤
      ∑ s ∈ (Icc 1 rX).filter (fun s ↦ M0 < Erdos456E.Phi s), 1 / (s : ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro s hs; simp only [hIrr, mem_filter] at hs ⊢; exact ⟨hs.1.1, hs.2⟩
    · intro _ _ _; positivity
  have hC : ∑ s ∈ Irr, U s ^ 2 ≤ Real.exp 12 * rX := by
    have := sum_U_pow_le rX 2
    norm_num at this
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun s _ _ ↦ by have := U_nonneg s; positivity)).trans this
  have hcard : (Irr.card : ℝ) ≤ rX := by
    have := card_le_card (filter_subset (fun s ↦ ¬ Reg M0 M1 s) (Icc 1 rX))
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  have hR0 : 0 ≤ R2 := by
    rw [hR2]; have : 0 ≤ Real.log ((W : ℝ) ^ 4) := Real.log_nonneg (one_le_pow₀ (by linarith))
    positivity
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hbig : ∑ s ∈ Irr, U s ^ 2 * ((X : ℝ) / s + 1) ≤
      X * ((∑ s ∈ Icc 1 rX, U s ^ 3 / s) / M1 +
        M1 ^ 2 * ∑ s ∈ (Icc 1 rX).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s) + Real.exp 12 * rX := by
    have h1 : (∑ s ∈ Irr, U s ^ 3 / s) / M1 ≤ (∑ s ∈ Icc 1 rX, U s ^ 3 / s) / M1 :=
      div_le_div_of_nonneg_right hA hM1.le
    have h2 := mul_le_mul_of_nonneg_left hB (sq_nonneg M1)
    have h3 := mul_le_mul_of_nonneg_left (_root_.add_le_add h1 h2) hX0
    linarith
  have hcoef : 0 ≤ 54 * U b ^ 2 := by have := U_nonneg b; positivity
  have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbig hcoef) (by positivity : (0:ℝ) ≤ Real.log W ^ 2)
  have := mul_le_mul_of_nonneg_right hcard hR0
  linarith
end Erdos456Final
end

end
