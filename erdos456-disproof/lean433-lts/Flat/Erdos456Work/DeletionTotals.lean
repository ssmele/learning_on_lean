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
import Flat.Erdos456Work.Irregular
import Flat.Erdos456Work.WitnessInner
import Flat.Erdos456Work.WitnessTuples
import Flat.Erdos456Work.WitnessTotal

section

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta
namespace Erdos456Final
open Finset Erdos456 Erdos456Goldfeld Erdos456Avg Erdos456Mertens
lemma sum_U2_le (B : ℕ) : ∑ b ∈ Icc 1 B, U b ^ 2 ≤ Real.exp 12 * B := by
  have := sum_U_pow_le B 2; norm_num at this; exact this
theorem E_total (B X W : ℕ) (hW : 2 ≤ W) :
    ∑ b ∈ Icc 1 B, ((Eset b X).card : ℝ) ≤
      54 * Real.exp 228 * B * B * X / Real.log W ^ 2 +
        B * B * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W) := by
  set R2 : ℝ := (W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W with hR2
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlW : 0 < Real.log W := Real.log_pos (by linarith)
  have hR0 : 0 ≤ R2 := by
    rw [hR2]; have : 0 ≤ Real.log ((W : ℝ) ^ 4) := Real.log_nonneg (one_le_pow₀ (by linarith))
    positivity
  have hpt : ∀ b ∈ Icc 1 B, ((Eset b X).card : ℝ) ≤
      54 * Real.exp 216 * B * X / Real.log W ^ 2 * U b ^ 2 + B * R2 := by
    intro b hb
    obtain ⟨hb1, hbB⟩ := mem_Icc.mp hb
    have h := E_bound b X W hb1 hW
    have hbR : (b : ℝ) ≤ B := by exact_mod_cast hbB
    have h1 : 54 * Real.exp 216 * U b ^ 2 * b * X / Real.log W ^ 2 ≤
        54 * Real.exp 216 * B * X / Real.log W ^ 2 * U b ^ 2 := by
      have : 54 * Real.exp 216 * U b ^ 2 * b * X / Real.log W ^ 2 =
          54 * Real.exp 216 * b * X / Real.log W ^ 2 * U b ^ 2 := by ring
      rw [this]; gcongr
    have h2 : (b : ℝ) * R2 ≤ B * R2 := mul_le_mul_of_nonneg_right hbR hR0
    rw [hR2] at h2; linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right]
  have hU := sum_U2_le B
  have hc : 0 ≤ 54 * Real.exp 216 * B * X / Real.log W ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hU hc
  have e : 54 * Real.exp 216 * B * X / Real.log W ^ 2 * (Real.exp 12 * B) =
      54 * Real.exp 228 * B * B * X / Real.log W ^ 2 := by
    rw [show (228 : ℝ) = 216 + 12 by norm_num, Real.exp_add]; ring
  rw [hR2]; push_cast; nlinarith
theorem I_total (M0 M1 : ℝ) (hM1 : 0 < M1) (B X W : ℕ) (hW : 2 ≤ W) :
    ∑ b ∈ Icc 1 B, ((Iset M0 M1 b X).card : ℝ) ≤
      54 * Real.exp 12 * B * (X * ((∑ s ∈ Icc 1 (Nat.sqrt X), U s ^ 3 / s) / M1 +
          M1 ^ 2 * ∑ s ∈ (Icc 1 (Nat.sqrt X)).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s) +
        Real.exp 12 * Nat.sqrt X) / Real.log W ^ 2 +
      B * (Nat.sqrt X * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + (W + 1))) := by
  set Q : ℝ := (X * ((∑ s ∈ Icc 1 (Nat.sqrt X), U s ^ 3 / s) / M1 +
          M1 ^ 2 * ∑ s ∈ (Icc 1 (Nat.sqrt X)).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s) +
        Real.exp 12 * Nat.sqrt X) with hQ
  set R : ℝ := Nat.sqrt X * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + (W + 1)) with hR
  have hpt : ∀ b ∈ Icc 1 B, ((Iset M0 M1 b X).card : ℝ) ≤ 54 * Q / Real.log W ^ 2 * U b ^ 2 + R := by
    intro b hb
    have h := I_bound M0 M1 hM1 b X W (mem_Icc.mp hb).1 hW
    have e : 54 * U b ^ 2 * Q / Real.log W ^ 2 = 54 * Q / Real.log W ^ 2 * U b ^ 2 := by ring
    rw [hQ, hR] at *; linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right]
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    have : 0 ≤ ∑ s ∈ Icc 1 (Nat.sqrt X), U s ^ 3 / s :=
      sum_nonneg (fun s _ ↦ by have := U_nonneg s; positivity)
    have : 0 ≤ ∑ s ∈ (Icc 1 (Nat.sqrt X)).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s :=
      sum_nonneg (fun _ _ ↦ by positivity)
    positivity
  have hc : 0 ≤ 54 * Q / Real.log W ^ 2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (sum_U2_le B) hc
  have e : 54 * Q / Real.log W ^ 2 * (Real.exp 12 * B) = 54 * Real.exp 12 * B * Q / Real.log W ^ 2 := by ring
  linarith
end Erdos456Final
end

end
