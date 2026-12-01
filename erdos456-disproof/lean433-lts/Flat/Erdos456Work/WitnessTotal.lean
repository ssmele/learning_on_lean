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
theorem W_total (M0 M1 : ℝ) (hM0 : 0 ≤ M0) (hM1 : 1 ≤ M1) (B X W : ℕ) (hB : 1 ≤ B) (hW : 2 ≤ W)
    (y : ℝ) (hy : 3 ≤ y) (hlog : Real.log ((B * Nat.sqrt X : ℕ) : ℝ) ≤ y) :
    ∑ b ∈ Icc 1 B, ((Wset M0 M1 b X).card : ℝ) ≤
      (5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54 * B *
          (Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832) + Real.exp (5832 * S ⌊y⌋₊))) *
          M0 * (X * (1 + Real.log (Nat.sqrt X)) + Nat.sqrt X) / Real.log W ^ 3 +
        B * B * ((W : ℝ) ^ 6 * (1 + Real.log ((W : ℝ) ^ 6)) ^ 9 + (W + 1)) *
          (Nat.sqrt X * (1 + Real.log (Nat.sqrt X))) := by
  classical
  set rX := Nat.sqrt X
  set RegS := (Icc 1 rX).filter (Reg M0 M1) with hRegS
  set Bsum : ℝ := Real.exp 2916 * B + Real.exp 24 * (B * (M1 ^ 6 * Real.exp 5832) + Real.exp (5832 * S ⌊y⌋₊))
    with hBsum
  set R3 : ℝ := (W : ℝ) ^ 6 * (1 + Real.log ((W : ℝ) ^ 6)) ^ 9 + (W + 1) with hR3
  set K : ℝ := (5 / 2) * (343 / 2) with hK
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlW : 0 < Real.log W := Real.log_pos (by linarith)
  have hBsum0 : 0 ≤ Bsum := by rw [hBsum]; positivity
  have hR0 : 0 ≤ R3 := by
    rw [hR3]; have : 0 ≤ Real.log ((W : ℝ) ^ 6) := Real.log_nonneg (one_le_pow₀ (by linarith))
    positivity
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB

  have h1 : ∑ b ∈ Icc 1 B, ((Wset M0 M1 b X).card : ℝ) ≤
      ∑ b ∈ Icc 1 B, ∑ s ∈ RegS, ∑ g ∈ s.divisors.filter (· < s),
        ∑ u ∈ (Icc 1 B).filter (fun u ↦ u * m (s / g) < b * (s / g)), (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) :=
    sum_le_sum (fun b hb ↦ W_card_le M0 M1 b B X (mem_Icc.mp hb).1 (mem_Icc.mp hb).2)
  have hswap : ∑ b ∈ Icc 1 B, ∑ s ∈ RegS, ∑ g ∈ s.divisors.filter (· < s),
        ∑ u ∈ (Icc 1 B).filter (fun u ↦ u * m (s / g) < b * (s / g)), (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) =
      ∑ s ∈ RegS, ∑ g ∈ s.divisors.filter (· < s), ∑ u ∈ Icc 1 B,
        ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m (s / g) < b * (s / g)), (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro s _
    rw [sum_comm]
    apply sum_congr rfl; intro g _
    split_ifs <;> first | rfl | simp | rw [sum_comm]
  rw [hswap] at h1
  refine h1.trans ?_

  have hsg : ∀ s ∈ RegS, ∀ g ∈ s.divisors.filter (· < s),
      ∑ u ∈ Icc 1 B, ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m (s / g) < b * (s / g)),
        (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) ≤
      K * M1 ^ 9 * Real.exp 54 * B * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 *
          (((s / g : ℕ) : ℝ) / m (s / g)) + B * B * R3 := by
    intro s hs g hg
    obtain ⟨hsI, hreg⟩ := mem_filter.mp hs
    obtain ⟨hs1, hsX⟩ := mem_Icc.mp hsI
    obtain ⟨hgd, hglt⟩ := mem_filter.mp hg
    obtain ⟨hgs, _⟩ := Nat.mem_divisors.mp hgd
    set d := s / g with hd
    have hg0 : 1 ≤ g := Nat.pos_of_dvd_of_pos hgs (by omega)
    have hsgd : s = g * d := (Nat.mul_div_cancel' hgs).symm
    have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd (by omega) hgs) (by omega)
    have hdX : d ≤ rX := (Nat.div_le_self s g).trans hsX
    have hmd : 1 ≤ m d := Erdos456StepC.one_le_m hd1
    have hlogd : Real.log ((B * d : ℕ) : ℝ) ≤ y := by
      refine le_trans (Real.log_le_log (by exact_mod_cast (by positivity : 0 < B * d)) ?_) hlog
      exact_mod_cast Nat.mul_le_mul_left B hdX

    have hrestr : ∑ u ∈ Icc 1 B, ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m d < b * d),
        (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) =
        ∑ u ∈ (Icc 1 B).filter (fun u ↦ u * m d < B * d), ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m d < b * d),
          (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) := by
      symm
      apply sum_filter_of_ne
      intro u _ hne
      by_contra hc
      push_neg at hc
      apply hne
      apply sum_eq_zero
      intro b hb
      exfalso
      obtain ⟨hbI, hcond⟩ := mem_filter.mp hb
      have : b * d ≤ B * d := Nat.mul_le_mul_right d (mem_Icc.mp hbI).2
      omega
    rw [hrestr]
    have hpt : ∀ u ∈ (Icc 1 B).filter (fun u ↦ u * m d < B * d),
        ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m d < b * d), (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) ≤
        K * M1 ^ 9 * U u ^ 3 * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 + B * R3 := by
      intro u hu
      have hu1 : 1 ≤ u := (mem_Icc.mp (mem_filter.mp hu).1).1
      have := bsum_bound M1 hM1 B s g d u X W hsgd hg0 hd1 hu1 hreg.2 hW y hy hlogd
      rw [hK, hBsum, hR3]
      linarith
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    have hU3 : ∑ u ∈ (Icc 1 B).filter (fun u ↦ u * m d < B * d), U u ^ 3 ≤
        Real.exp 54 * (((B * d : ℕ) : ℝ) / m d) := by
      set M := B * d / m d
      have hsub : (Icc 1 B).filter (fun u ↦ u * m d < B * d) ⊆ Icc 1 M := by
        intro u hu
        obtain ⟨huI, hlt⟩ := mem_filter.mp hu
        exact mem_Icc.mpr ⟨(mem_Icc.mp huI).1, (Nat.le_div_iff_mul_le (by omega)).mpr hlt.le⟩
      have h2 := sum_U_pow_le M 3
      norm_num at h2
      have hM : (M : ℝ) ≤ ((B * d : ℕ) : ℝ) / m d := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < m d))]
        exact_mod_cast Nat.div_mul_le_self (B * d) (m d)
      calc ∑ u ∈ (Icc 1 B).filter (fun u ↦ u * m d < B * d), U u ^ 3 ≤ ∑ u ∈ Icc 1 M, U u ^ 3 :=
            sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ ↦ by have := U_nonneg u; positivity)
        _ ≤ Real.exp 54 * M := h2
        _ ≤ Real.exp 54 * (((B * d : ℕ) : ℝ) / m d) := by gcongr
    have hcardu : (((Icc 1 B).filter (fun u ↦ u * m d < B * d)).card : ℝ) ≤ B := by
      have := card_le_card (filter_subset (fun u ↦ u * m d < B * d) (Icc 1 B))
      simp only [Nat.card_Icc, add_tsub_cancel_right] at this
      exact_mod_cast this
    have hcoef : 0 ≤ K * M1 ^ 9 * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 := by
      rw [hK]; have : 0 ≤ M1 := by linarith
      positivity
    have e1 : ∑ u ∈ (Icc 1 B).filter (fun u ↦ u * m d < B * d),
        K * M1 ^ 9 * U u ^ 3 * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 =
        K * M1 ^ 9 * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 *
          ∑ u ∈ (Icc 1 B).filter (fun u ↦ u * m d < B * d), U u ^ 3 := by
      rw [mul_sum]; apply sum_congr rfl; intro u _; ring
    rw [e1]
    have h3 := mul_le_mul_of_nonneg_left hU3 hcoef
    have h4 := mul_le_mul_of_nonneg_right hcardu (show 0 ≤ (B : ℝ) * R3 by positivity)
    have e2 : K * M1 ^ 9 * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 *
        (Real.exp 54 * (((B * d : ℕ) : ℝ) / m d)) =
        K * M1 ^ 9 * Real.exp 54 * B * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 *
          ((d : ℝ) / m d) := by push_cast; ring
    rw [e2] at h3
    nlinarith

  have hs : ∀ s ∈ RegS, ∑ g ∈ s.divisors.filter (· < s),
      ∑ u ∈ Icc 1 B, ∑ b ∈ (Icc 1 B).filter (fun b ↦ u * m (s / g) < b * (s / g)),
        (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) ≤
      K * M1 ^ 9 * Real.exp 54 * B * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 * M0 +
        B * B * R3 * (s.divisors.card : ℝ) := by
    intro s hs
    obtain ⟨hsI, hreg⟩ := mem_filter.mp hs
    have hs1 := (mem_Icc.mp hsI).1
    refine (sum_le_sum (hsg s hs)).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_div_m_eq_Phi s hs1]
    have hcoef : 0 ≤ K * M1 ^ 9 * Real.exp 54 * B * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 := by
      rw [hK]; have : 0 ≤ M1 := by linarith
      positivity
    have h1 := mul_le_mul_of_nonneg_left hreg.1 hcoef
    have hc : (((s.divisors.filter (· < s)).card : ℕ) : ℝ) ≤ (s.divisors.card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset _ _)
    have h2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ (B : ℝ) * B * R3 by positivity)
    linarith
  refine (sum_le_sum hs).trans ?_
  rw [sum_add_distrib]

  have hXs : ∑ s ∈ RegS, ((X : ℝ) / s + 1) ≤ X * (1 + Real.log rX) + rX := by
    calc ∑ s ∈ RegS, ((X : ℝ) / s + 1) ≤ ∑ s ∈ Icc 1 rX, ((X : ℝ) / s + 1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
      _ = X * ∑ s ∈ Icc 1 rX, (1 : ℝ) / s + rX := by
          rw [sum_add_distrib, mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          congr 1
          apply sum_congr rfl; intro s _; ring
      _ ≤ X * (1 + Real.log rX) + rX := by
          gcongr
          have := harmonic_le_one_add_log rX
          rw [harmonic_eq_sum_Icc] at this
          push_cast at this
          simpa [one_div] using this
  have hτ : ∑ s ∈ RegS, (s.divisors.card : ℝ) ≤ rX * (1 + Real.log rX) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans (sum_tau_le rX)
  have e1 : ∑ s ∈ RegS, K * M1 ^ 9 * Real.exp 54 * B * Bsum * ((X : ℝ) / s + 1) / Real.log W ^ 3 * M0 =
      K * M1 ^ 9 * Real.exp 54 * B * Bsum * M0 / Real.log W ^ 3 * ∑ s ∈ RegS, ((X : ℝ) / s + 1) := by
    rw [mul_sum]; apply sum_congr rfl; intro s _; ring
  have e2 : ∑ s ∈ RegS, B * B * R3 * (s.divisors.card : ℝ) = B * B * R3 * ∑ s ∈ RegS, (s.divisors.card : ℝ) := by
    rw [mul_sum]
  rw [e1, e2]
  have hc1 : 0 ≤ K * M1 ^ 9 * Real.exp 54 * B * Bsum * M0 / Real.log W ^ 3 := by
    rw [hK]; have : 0 ≤ M1 := by linarith
    positivity
  have h1 := mul_le_mul_of_nonneg_left hXs hc1
  have h2 := mul_le_mul_of_nonneg_left hτ (show 0 ≤ (B : ℝ) * B * R3 by positivity)
  have e3 : K * M1 ^ 9 * Real.exp 54 * B * Bsum * M0 / Real.log W ^ 3 * (X * (1 + Real.log rX) + rX) =
      (5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54 * B * Bsum * M0 * (X * (1 + Real.log rX) + rX) /
        Real.log W ^ 3 := by rw [hK]; ring
  linarith
end Erdos456Final
end

end
