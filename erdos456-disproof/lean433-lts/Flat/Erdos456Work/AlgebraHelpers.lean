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
import Flat.Erdos456Work.Population

section

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta
namespace Erdos456Final
lemma E_term (X L ε B lW Rem CE : ℝ) (hX : 0 ≤ X) (hL : 0 < L) (hε : 0 ≤ ε) (hB0 : 0 ≤ B)
    (hB : B ≤ ε * L) (hlW : L / 80 ≤ lW) (hCE : 0 ≤ CE) (hCEe : CE * 6400 * ε ≤ 1 / 100)
    (hRem : Rem ≤ ε * X / 1000) :
    CE * B * B * X / lW ^ 2 + Rem ≤ ε * X / 100 + ε * X / 1000 := by
  have hlW0 : 0 < lW := by linarith [div_pos hL (show (0:ℝ) < 80 by norm_num)]
  have h1 : CE * B * B * X / lW ^ 2 ≤ CE * (ε * L) * (ε * L) * X / (L / 80) ^ 2 := by
    apply div_le_div₀ (by positivity) (by gcongr) (by positivity)
    exact pow_le_pow_left₀ (by positivity) hlW 2
  have e : CE * (ε * L) * (ε * L) * X / (L / 80) ^ 2 = (CE * 6400 * ε) * (ε * X) := by
    field_simp; ring
  have h2 : (CE * 6400 * ε) * (ε * X) ≤ (1 / 100) * (ε * X) :=
    mul_le_mul_of_nonneg_right hCEe (by positivity)
  linarith
lemma I_term (X L ε B lW A SP M1 η Rem CA : ℝ) (hX : 0 ≤ X) (hL : 0 < L) (hε : 0 ≤ ε)
    (hB0 : 0 ≤ B) (hB : B ≤ ε * L) (hlW : L / 80 ≤ lW) (hM1 : 0 < M1) (hη : 0 ≤ η)
    (hA0 : 0 ≤ A) (hA : A ≤ CA * L) (hSP0 : 0 ≤ SP) (hSP : SP ≤ η * L) (hCA : 0 ≤ CA)
    (h1 : 54 * Real.exp 12 * 6400 * CA / M1 ≤ 1 / 100)
    (h2 : 54 * Real.exp 12 * 6400 * (M1 ^ 2 * η) ≤ 1 / 100)
    (hRem : Rem ≤ ε * X / 1000) :
    54 * Real.exp 12 * B * (X * (A / M1 + M1 ^ 2 * SP)) / lW ^ 2 + Rem ≤ ε * X / 50 + ε * X / 1000 := by
  have hlW0 : 0 < lW := by linarith [div_pos hL (show (0:ℝ) < 80 by norm_num)]
  have hin : A / M1 + M1 ^ 2 * SP ≤ (CA / M1 + M1 ^ 2 * η) * L := by
    have : A / M1 ≤ CA * L / M1 := div_le_div_of_nonneg_right hA hM1.le
    have : M1 ^ 2 * SP ≤ M1 ^ 2 * (η * L) := mul_le_mul_of_nonneg_left hSP (sq_nonneg M1)
    have e : (CA / M1 + M1 ^ 2 * η) * L = CA * L / M1 + M1 ^ 2 * (η * L) := by ring
    linarith
  have hk : 0 ≤ CA / M1 + M1 ^ 2 * η := by positivity
  have hm1 : 54 * Real.exp 12 * B * (X * (A / M1 + M1 ^ 2 * SP)) / lW ^ 2 ≤
      54 * Real.exp 12 * (ε * L) * (X * ((CA / M1 + M1 ^ 2 * η) * L)) / (L / 80) ^ 2 := by
    apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by positivity) hlW 2)
    have : 0 ≤ A / M1 + M1 ^ 2 * SP := by positivity
    gcongr
  have e : 54 * Real.exp 12 * (ε * L) * (X * ((CA / M1 + M1 ^ 2 * η) * L)) / (L / 80) ^ 2 =
      (54 * Real.exp 12 * 6400 * CA / M1 + 54 * Real.exp 12 * 6400 * (M1 ^ 2 * η)) * (ε * X) := by
    field_simp; ring
  have h3 : (54 * Real.exp 12 * 6400 * CA / M1 + 54 * Real.exp 12 * 6400 * (M1 ^ 2 * η)) * (ε * X) ≤
      (1 / 50) * (ε * X) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith
lemma W_term (X L ε B lW Bs M0 T Rem CW : ℝ) (hX : 0 ≤ X) (hL : 0 < L) (hε : 0 ≤ ε)
    (hB0 : 0 ≤ B) (hB : B ≤ ε * L) (hlW : L / 80 ≤ lW) (hM0 : 0 ≤ M0) (hBs0 : 0 ≤ Bs) (hBs : Bs ≤ CW * B)
    (hT0 : 0 ≤ T) (hT : T ≤ 2 * X * L) (hCW : 0 ≤ CW) (K : ℝ) (hK : 0 ≤ K)
    (hc : K * CW * M0 * 1024000 * ε ≤ 1 / 100) (hRem : Rem ≤ ε * X / 1000) :
    K * B * Bs * M0 * T / lW ^ 3 + Rem ≤ ε * X / 100 + ε * X / 1000 := by
  have hlW0 : 0 < lW := by linarith [div_pos hL (show (0:ℝ) < 80 by norm_num)]
  have hm : K * B * Bs * M0 * T / lW ^ 3 ≤ K * (ε * L) * (CW * (ε * L)) * M0 * (2 * X * L) / (L / 80) ^ 3 := by
    apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ (by positivity) hlW 3)
    have hBs' : Bs ≤ CW * (ε * L) := hBs.trans (mul_le_mul_of_nonneg_left hB hCW)
    gcongr
  have e : K * (ε * L) * (CW * (ε * L)) * M0 * (2 * X * L) / (L / 80) ^ 3 =
      (K * CW * M0 * 1024000 * ε) * (ε * X) := by field_simp; ring
  have h3 : (K * CW * M0 * 1024000 * ε) * (ε * X) ≤ (1 / 100) * (ε * X) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  linarith
lemma final_alg2 (G E I Wt cnt X ε : ℝ) (hX : 0 ≤ X) (hε : 0 ≤ ε) (h : G - E - I - Wt ≤ cnt)
    (hG : ε * X / 16 ≤ G) (hE : E ≤ ε * X / 100 + ε * X / 1000)
    (hI : I ≤ ε * X / 50 + ε * X / 1000) (hW : Wt ≤ ε * X / 100 + ε * X / 1000) :
    ε * X / 64 ≤ cnt := by
  have : 0 ≤ ε * X := by positivity
  linarith
end Erdos456Final
end

end
