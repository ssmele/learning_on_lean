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
import Flat.Erdos456Work.DeletionTotals

section

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta
namespace Erdos456Final
open Finset Erdos456 Erdos456Goldfeld Erdos456Avg Erdos456Mertens Filter
lemma pop_bound (X0 : ℕ) (hG : ∀ X : ℕ, X0 ≤ X → ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X →
      (X : ℝ) / (4 * Real.log (b * X : ℕ)) ≤ (Gset b X).card)
    (X B : ℕ) (ε : ℝ) (hX : X0 ≤ X) (hX2 : 2 ≤ X) (hBlog : (B : ℝ) ≤ Real.log X) (hBX : B ≤ X)
    (hBe : ε * Real.log X / 2 ≤ B) :
    ε * X / 16 ≤ ∑ b ∈ Icc 1 B, ((Gset b X).card : ℝ) := by
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpt : ∀ b ∈ Icc 1 B, (X : ℝ) / (8 * Real.log X) ≤ (Gset b X).card := by
    intro b hb
    obtain ⟨hb1, hbB⟩ := mem_Icc.mp hb
    have hbL : (b : ℝ) ≤ Real.log X := (by exact_mod_cast hbB : (b : ℝ) ≤ B).trans hBlog
    have h := hG X hX b hb1 hbL
    have hlog : Real.log ((b * X : ℕ) : ℝ) ≤ 2 * Real.log X := by
      have : ((b * X : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
        push_cast
        have : (b : ℝ) ≤ X := by exact_mod_cast hbB.trans hBX
        nlinarith
      have h2 := Real.log_le_log (by exact_mod_cast (by positivity : 0 < b * X)) this
      rw [Real.log_pow] at h2; exact_mod_cast h2
    have hlpos : 0 < Real.log ((b * X : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by nlinarith : 1 < b * X))
    calc (X : ℝ) / (8 * Real.log X) ≤ (X : ℝ) / (4 * Real.log ((b * X : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ _ := h
  refine le_trans ?_ (sum_le_sum hpt)
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have : ε * Real.log X / 2 * X ≤ (B : ℝ) * X := mul_le_mul_of_nonneg_right hBe (by positivity)
  nlinarith
lemma W_facts (X : ℕ) (h2 : 2 ≤ (X : ℝ) ^ (1 / 40 : ℝ)) (hl : 80 * Real.log 2 ≤ Real.log X) :
    2 ≤ ⌊(X : ℝ) ^ (1 / 40 : ℝ)⌋₊ ∧ (⌊(X : ℝ) ^ (1 / 40 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 40 : ℝ) ∧
      Real.log X / 80 ≤ Real.log ⌊(X : ℝ) ^ (1 / 40 : ℝ)⌋₊ := by
  set r := (X : ℝ) ^ (1 / 40 : ℝ)
  have hr0 : 0 < r := by linarith
  have hW1 : r - 1 < ⌊r⌋₊ := Nat.sub_one_lt_floor r
  have hW2 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0.le
  refine ⟨?_, hW2, ?_⟩
  · have : (1 : ℝ) < ⌊r⌋₊ := by linarith
    have : 1 < ⌊r⌋₊ := by exact_mod_cast this
    omega
  · have hX0 : (0 : ℝ) < X := by
      rcases Nat.eq_zero_or_pos X with h | h
      · rw [h] at hl; simp at hl; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      · exact_mod_cast h
    have h := Real.log_le_log (by positivity) (show r / 2 ≤ ⌊r⌋₊ by linarith)
    rw [Real.log_div hr0.ne' (by norm_num), Real.log_rpow hX0] at h
    linarith
end Erdos456Final
end

end
