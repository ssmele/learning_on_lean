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
import Flat.Erdos456Work.AlgebraHelpers
import Flat.Erdos456Work.Remainders
import Flat.Erdos456Work.APError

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
set_option maxHeartbeats 1000000 in
theorem density_at (X0 : ℕ) (hG : ∀ X : ℕ, X0 ≤ X → ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X →
      (X : ℝ) / (4 * Real.log (b * X : ℕ)) ≤ (Gset b X).card)
    (M0 M1 η ε CA : ℝ) (hM0 : 0 ≤ M0) (hM1 : 1 ≤ M1) (hη : 0 ≤ η) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hCA : CA = Real.exp (2 + 2 * (4 * ((3 : ℕ) : ℝ) * 3 ^ (3 - 1)) + C2))
    (hPhi : ∀ Y : ℕ, 2 ≤ Y → ∑ s ∈ (Icc 1 Y).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s ≤ η * Real.log Y)
    (hc1 : 54 * Real.exp 228 * 6400 * ε ≤ 1 / 100)
    (hc2 : 54 * Real.exp 12 * 6400 * CA / M1 ≤ 1 / 100)
    (hc3 : 54 * Real.exp 12 * 6400 * (M1 ^ 2 * η) ≤ 1 / 100)
    (hc4 : (5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54 *
      (Real.exp 2916 + Real.exp 24 * (M1 ^ 6 * Real.exp 5832) + Real.exp 24) * M0 * 1024000 * ε ≤ 1 / 100)
    (X : ℕ) (hX0 : X0 ≤ X) (hX16 : 16 ≤ X) (hL8 : 8 ≤ ε * Real.log X) (hL80 : 80 * Real.log 2 ≤ Real.log X)
    (hr : 2 ≤ (X : ℝ) ^ (1 / 40 : ℝ))
    (hrem : (216 * Real.exp 24 + 3) * (1 + Real.log X) ^ 12 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ ε * X / 1000)
    (hEap : Real.exp (5832 * S ⌊2 * Real.log X + 3⌋₊) ≤ ε * Real.log X / 2) :
    ε * X / 64 ≤ (Nat.count (fun n ↦ m n = p n) X : ℝ) := by
  classical
  set L := Real.log X with hLdef
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXR0 : (0 : ℝ) ≤ X := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := by linarith
  have hL3 : 3 ≤ L := by have := Real.log_two_gt_d9; norm_num at this; linarith
  have hLX : L ≤ X := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

  set B := ⌊ε * L⌋₊ with hBdef
  have hB1 : ε * L - 1 < B := Nat.sub_one_lt_floor _
  have hB2 : (B : ℝ) ≤ ε * L := Nat.floor_le (by positivity)
  have hBe : ε * L / 2 ≤ B := by linarith
  have hBL : (B : ℝ) ≤ L := hB2.trans (by nlinarith)
  have hB1' : 1 ≤ B := by
    have : (1 : ℝ) ≤ B := by linarith
    exact_mod_cast this
  have hBX : B ≤ X := by
    have : (B : ℝ) ≤ X := hBL.trans hLX
    exact_mod_cast this

  obtain ⟨hW2, hWr, hlW⟩ := W_facts X hr hL80
  set W := ⌊(X : ℝ) ^ (1 / 40 : ℝ)⌋₊ with hWdef

  set rX := Nat.sqrt X with hrXdef
  have hrX4 : 4 ≤ rX := by
    rw [hrXdef]; calc 4 = Nat.sqrt 16 := by norm_num
      _ ≤ Nat.sqrt X := Nat.sqrt_le_sqrt hX16
  have hrXR : (rX : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
  have hrX1 : (1 : ℝ) ≤ rX := by exact_mod_cast (by omega : 1 ≤ rX)
  have hrXX : rX ≤ X := Nat.sqrt_le_self X
  have hlrX : Real.log rX ≤ L / 2 := by
    have h := Real.log_le_log (by linarith) (hrXR.trans (le_of_eq (Real.sqrt_eq_rpow (X : ℝ)).symm))
    rw [Real.log_sqrt hXR0] at h; exact h

  have hcnt := count_ge M0 M1 X B hBX
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib] at hcnt
  have hpop := pop_bound X0 hG X B ε hX0 (by omega) hBL hBX hBe

  obtain ⟨hrE, hrI, hrW⟩ := rem_le (X : ℝ) W B rX hX1 (by exact_mod_cast hW2) hWr (by positivity)
    (by linarith) hrX1 hrXR
  have hCr3 : (3 : ℝ) ≤ 216 * Real.exp 24 + 3 := by have := Real.exp_pos 24; linarith
  have hpow0 : 0 ≤ (1 + L) ^ 12 * (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hrem3 : 3 * (1 + L) ^ 12 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ ε * X / 1000 := by
    have := mul_le_mul_of_nonneg_right hCr3 hpow0
    nlinarith

  have hEt := E_total B X W hW2
  have hE : ∑ b ∈ Icc 1 B, ((Eset b X).card : ℝ) ≤ ε * X / 100 + ε * X / 1000 := by
    refine hEt.trans ?_
    have h := E_term (X : ℝ) L ε B (Real.log W) _ (54 * Real.exp 228) hXR0 hL0 hε0.le (by positivity) hB2 hlW
      (by positivity) (by linarith) (by push_cast at hrE ⊢; linarith)
    have e : 54 * Real.exp 228 * (B : ℝ) * B * X / Real.log W ^ 2 = 54 * Real.exp 228 * B * B * X / Real.log W ^ 2 := rfl
    push_cast at h ⊢; linarith

  have hM1p : 0 < M1 := by linarith
  have hIt := I_total M0 M1 hM1p B X W hW2
  have hA : ∑ s ∈ Icc 1 rX, U s ^ 3 / s ≤ CA * L := by
    have h := sum_U_pow_div_le 3 rX (by omega)
    rw [hCA]
    have hCApos : 0 ≤ Real.exp (2 + 2 * (4 * ((3 : ℕ) : ℝ) * 3 ^ (3 - 1)) + C2) := (Real.exp_pos _).le
    have : Real.log rX ≤ L := by linarith
    calc ∑ s ∈ Icc 1 rX, U s ^ 3 / s ≤ Real.exp (2 + 2 * (4 * ((3 : ℕ) : ℝ) * 3 ^ (3 - 1)) + C2) * Real.log rX := h
      _ ≤ _ := by gcongr
  have hSP : ∑ s ∈ (Icc 1 rX).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s ≤ η * L := by
    have := hPhi rX (by omega)
    have h2 : η * Real.log rX ≤ η * L := mul_le_mul_of_nonneg_left (by linarith) hη
    linarith
  have hI : ∑ b ∈ Icc 1 B, ((Iset M0 M1 b X).card : ℝ) ≤ ε * X / 50 + ε * X / 1000 := by
    refine hIt.trans ?_
    set A := ∑ s ∈ Icc 1 rX, U s ^ 3 / s
    set SP := ∑ s ∈ (Icc 1 rX).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s
    have hA0 : 0 ≤ A := sum_nonneg (fun s _ ↦ by have := U_nonneg s; positivity)
    have hSP0 : 0 ≤ SP := sum_nonneg (fun _ _ ↦ by positivity)
    have hCA0 : 0 ≤ CA := by rw [hCA]; exact (Real.exp_pos _).le
    have hlW0 : 0 < Real.log W := by linarith [div_pos hL0 (show (0:ℝ) < 80 by norm_num)]
    have h := I_term (X : ℝ) L ε B (Real.log W) A SP M1 η
      (54 * Real.exp 12 * B * (Real.exp 12 * rX) / Real.log W ^ 2 +
        B * (rX * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + (W + 1)))) CA
      hXR0 hL0 hε0.le (by positivity) hB2 hlW hM1p hη hA0 hA hSP0 hSP hCA0 hc2 hc3
      (by push_cast at hrI ⊢; linarith)
    have e : 54 * Real.exp 12 * (B : ℝ) * (X * (A / M1 + M1 ^ 2 * SP) + Real.exp 12 * rX) / Real.log W ^ 2 +
        B * (rX * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + (W + 1))) =
        54 * Real.exp 12 * B * (X * (A / M1 + M1 ^ 2 * SP)) / Real.log W ^ 2 +
        (54 * Real.exp 12 * B * (Real.exp 12 * rX) / Real.log W ^ 2 +
          B * (rX * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + (W + 1)))) := by ring
    rw [e]; exact h

  set y : ℝ := 2 * L + 3 with hy
  have hy3 : 3 ≤ y := by linarith
  have hlogBr : Real.log ((B * rX : ℕ) : ℝ) ≤ y := by
    have h1 : ((B * rX : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
      push_cast
      have : (B : ℝ) ≤ X := by exact_mod_cast hBX
      have : (rX : ℝ) ≤ X := by exact_mod_cast hrXX
      nlinarith
    have h2 := Real.log_le_log (by exact_mod_cast (by positivity : 0 < B * rX)) h1
    rw [Real.log_pow] at h2
    have h3 : Real.log ((B * rX : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast h2
    linarith
  have hWt := W_total M0 M1 hM0 hM1 B X W hB1' hW2 y hy3 hlogBr
  have hEap' : Real.exp (5832 * S ⌊y⌋₊) ≤ B := by
    rw [hy]; linarith
  set Cb : ℝ := Real.exp 2916 + Real.exp 24 * (M1 ^ 6 * Real.exp 5832) + Real.exp 24 with hCb
  set Bs : ℝ := Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832) + Real.exp (5832 * S ⌊y⌋₊))
    with hBs
  have hBsle : Bs ≤ Cb * B := by
    have h := mul_le_mul_of_nonneg_left hEap' (Real.exp_pos 24).le
    calc Bs = Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832)) +
          Real.exp 24 * Real.exp (5832 * S ⌊y⌋₊) := by rw [hBs]; ring
      _ ≤ Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832)) + Real.exp 24 * B := by
          linarith only [h]
      _ = Cb * B := by rw [hCb]; ring
  have hT : (X : ℝ) * (1 + Real.log rX) + rX ≤ 2 * X * L := by
    have h0 : (rX : ℝ) ≤ X := by exact_mod_cast hrXX
    have h1 : (X : ℝ) * (1 + Real.log rX) ≤ X * L :=
      mul_le_mul_of_nonneg_left (by linarith only [hlrX, hL3]) hXR0
    have h2 : (X : ℝ) ≤ X * L := le_mul_of_one_le_right hXR0 (by linarith only [hL3])
    linarith only [h0, h1, h2]
  have hW : ∑ b ∈ Icc 1 B, ((Wset M0 M1 b X).card : ℝ) ≤ ε * X / 100 + ε * X / 1000 := by
    refine hWt.trans ?_
    have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
    have hT0 : 0 ≤ (X : ℝ) * (1 + Real.log rX) + rX := by
      have : 0 ≤ Real.log rX := Real.log_nonneg hrX1
      positivity
    have hK0 : 0 ≤ (5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54 := by positivity
    have h := W_term (X : ℝ) L ε B (Real.log W) Bs M0 ((X : ℝ) * (1 + Real.log rX) + rX)
      (B * B * ((W : ℝ) ^ 6 * (1 + Real.log ((W : ℝ) ^ 6)) ^ 9 + (W + 1)) * (rX * (1 + Real.log rX))) Cb
      hXR0 hL0 hε0.le (by positivity) hB2 hlW hM0 hBs0 hBsle hT0 hT (by rw [hCb]; positivity)
      ((5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54) hK0 (by rw [hCb]; linarith)
      (by push_cast at hrW ⊢; linarith)
    have e : (5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54 * (B : ℝ) * Bs * M0 *
        ((X : ℝ) * (1 + Real.log rX) + rX) / Real.log W ^ 3 =
        (5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54 * B * Bs * M0 * ((X : ℝ) * (1 + Real.log rX) + rX) /
          Real.log W ^ 3 := rfl
    rw [hBs] at h
    linarith
  exact final_alg2 _ _ _ _ _ (X : ℝ) ε hXR0 hε0.le hcnt hpop hE hI hW
end Erdos456Final
end

end
