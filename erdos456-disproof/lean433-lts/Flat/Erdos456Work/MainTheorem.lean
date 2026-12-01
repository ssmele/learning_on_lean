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
import Flat.Erdos456Work.DensityAt

section

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta
namespace Erdos456Final
open Finset Erdos456 Erdos456Goldfeld Erdos456Avg Erdos456Mertens Filter Topology
lemma small_mul (D D' : ℝ) (hD : 0 ≤ D) (hD' : 0 ≤ D') :
    D * min 1 (1 / (100 * (D + D') + 1)) ≤ 1 / 100 := by
  have hpos : 0 < 100 * (D + D') + 1 := by positivity
  calc D * min 1 (1 / (100 * (D + D') + 1)) ≤ D * (1 / (100 * (D + D') + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hD
    _ ≤ 1 / 100 := by
        rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num)]; nlinarith
lemma ev_rem (ε Cr : ℝ) (hε : 0 < ε) (hCr : 0 < Cr) :
    ∀ᶠ t : ℝ in atTop, Cr * (1 + Real.log t) ^ 12 * t ^ (3 / 4 : ℝ) ≤ ε * t / 1000 := by
  have h4 := ev_polylog 12 (s := 1 / 4) (δ := ε / (1000 * Cr)) (by norm_num) (by positivity)
  filter_upwards [h4, eventually_gt_atTop 0] with t ht ht0
  have hX34 : t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t := by rw [← Real.rpow_add ht0]; norm_num
  have hp : 0 ≤ t ^ (3 / 4 : ℝ) := by positivity
  calc Cr * (1 + Real.log t) ^ 12 * t ^ (3 / 4 : ℝ) ≤ Cr * (ε / (1000 * Cr) * t ^ (1 / 4 : ℝ)) *
        t ^ (3 / 4 : ℝ) := by gcongr
    _ = ε / 1000 * (t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ)) := by field_simp
    _ = ε * t / 1000 := by rw [hX34]; ring
lemma ev_Eap (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, Real.exp (5832 * S ⌊2 * Real.log t + 3⌋₊) ≤ ε * Real.log t / 2 := by
  have hE50 : 0 < Real.exp (5832 * C2) := Real.exp_pos _
  have hz : Tendsto (fun t : ℝ ↦ 2 * Real.log t + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ 3 (Real.tendsto_log_atTop.const_mul_atTop (by norm_num))
  have h5 := hz.eventually (ev_polylog 5832 (s := 1) (δ := ε / (8 * Real.exp (5832 * C2)))
    (by norm_num) (by positivity))
  have h3 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (3 : ℝ))
  filter_upwards [h5, h3] with t ht hL3
  beta_reduce at ht
  generalize hZ : (1 + Real.log (2 * Real.log t + 3)) ^ 5832 = Z at ht
  rw [Real.rpow_one] at ht
  have hy3 : (3 : ℝ) ≤ 2 * Real.log t + 3 := by linarith only [hL3]
  have h1 := Eap_le (2 * Real.log t + 3) hy3
  rw [hZ] at h1
  clear hZ
  generalize Real.log t = L at *
  generalize Real.exp (5832 * C2) = E5 at *
  have h2 : E5 * Z ≤ E5 * (ε / (8 * E5) * (2 * L + 3)) := mul_le_mul_of_nonneg_left ht hE50.le
  have h3' : E5 * (ε / (8 * E5) * (2 * L + 3)) = ε * (2 * L + 3) / 8 := by field_simp
  have h4' : ε * (2 * L + 3) / 8 ≤ ε * L / 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have := mul_le_mul_of_nonneg_left (show (6 : ℝ) ≤ 4 * L by linarith only [hL3]) hε.le
    linarith only [this]
  linarith only [h1, h2, h3', h4']
theorem main_density : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ X : ℕ in atTop, c * X ≤ (Nat.count (fun n ↦ m n = p n) X : ℝ) := by
  classical
  obtain ⟨X0, hG⟩ := goldfeld_ev
  set CA : ℝ := Real.exp (2 + 2 * (4 * ((3 : ℕ) : ℝ) * 3 ^ (3 - 1)) + C2) with hCA
  have hCA0 : 0 < CA := Real.exp_pos _
  set Q1 : ℝ := 54 * Real.exp 12 * 6400 * CA with hQ1
  have hQ1p : 0 < Q1 := by positivity
  set M1 : ℝ := max 1 (100 * Q1) with hM1def
  have hM1 : 1 ≤ M1 := le_max_left _ _
  have hM1p : 0 < M1 := by linarith
  have hc2 : 54 * Real.exp 12 * 6400 * CA / M1 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ hM1p (by norm_num)]
    have : 100 * Q1 ≤ M1 := le_max_right _ _
    rw [hQ1] at this; linarith
  set Q2 : ℝ := 54 * Real.exp 12 * 6400 * M1 ^ 2 with hQ2
  have hQ2p : 0 < Q2 := by positivity
  set η : ℝ := 1 / (100 * Q2) with hηdef
  have hη : 0 < η := by positivity
  have hc3 : 54 * Real.exp 12 * 6400 * (M1 ^ 2 * η) ≤ 1 / 100 := by
    have e : 54 * Real.exp 12 * 6400 * (M1 ^ 2 * η) = Q2 * η := by rw [hQ2]; ring
    rw [e, hηdef, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨M0', hM0'⟩ := Erdos456E.Phi_tight η hη
  set M0 : ℝ := max M0' 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hPhi : ∀ Y : ℕ, 2 ≤ Y →
      ∑ s ∈ (Icc 1 Y).filter (fun s ↦ M0 < Erdos456E.Phi s), (1 : ℝ) / s ≤ η * Real.log Y := by
    intro Y hY
    refine le_trans ?_ (hM0' Y hY)
    apply sum_le_sum_of_subset_of_nonneg
    · intro s hs
      simp only [mem_filter] at hs ⊢
      exact ⟨hs.1, lt_of_le_of_lt (le_max_left _ _) hs.2⟩
    · intro _ _ _; positivity
  set D1 : ℝ := 54 * Real.exp 228 * 6400 with hD1
  set D2 : ℝ := (5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54 *
      (Real.exp 2916 + Real.exp 24 * (M1 ^ 6 * Real.exp 5832) + Real.exp 24) * M0 * 1024000 with hD2
  have hD10 : 0 ≤ D1 := by positivity
  have hD20 : 0 ≤ D2 := by positivity
  set ε : ℝ := min 1 (1 / (100 * (D1 + D2) + 1)) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hc1 : 54 * Real.exp 228 * 6400 * ε ≤ 1 / 100 := small_mul D1 D2 hD10 hD20
  have hc4 : (5 / 2) * (343 / 2) * M1 ^ 9 * Real.exp 54 *
      (Real.exp 2916 + Real.exp 24 * (M1 ^ 6 * Real.exp 5832) + Real.exp 24) * M0 * 1024000 * ε ≤ 1 / 100 := by
    have := small_mul D2 D1 hD20 hD10
    rw [add_comm D2 D1] at this
    exact this
  have hCr0 : 0 < 216 * Real.exp 24 + 3 := by positivity
  have ev1 : ∀ᶠ t : ℝ in atTop, (X0 : ℝ) ≤ t ∧ 16 ≤ t := (eventually_ge_atTop _).and (eventually_ge_atTop _)
  have ev2 : ∀ᶠ t : ℝ in atTop, 8 / ε ≤ Real.log t ∧ 80 * Real.log 2 ≤ Real.log t :=
    Real.tendsto_log_atTop.eventually ((eventually_ge_atTop _).and (eventually_ge_atTop _))
  have ev3 : ∀ᶠ t : ℝ in atTop, 2 ≤ t ^ (1 / 40 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually (eventually_ge_atTop 2)
  have hall := tendsto_natCast_atTop_atTop.eventually
    (ev1.and (ev2.and (ev3.and ((ev_rem ε _ hε0 hCr0).and (ev_Eap ε hε0)))))
  clear_value CA Q1 M1 Q2 η M0 D1 D2 ε
  refine ⟨ε / 64, by positivity, ?_⟩
  filter_upwards [hall] with X hX
  obtain ⟨⟨hX0, hX16⟩, ⟨hL8, hL80⟩, hr, hrem, hEap⟩ := hX
  have hL8' : 8 ≤ ε * Real.log X := by rw [div_le_iff₀ hε0] at hL8; linarith only [hL8]
  have hd := density_at X0 hG M0 M1 η ε CA hM0 hM1 hη.le hε0 hε1 hCA hPhi hc1 hc2 hc3 hc4 X
    (by exact_mod_cast hX0) (by exact_mod_cast hX16) hL8' hL80 hr hrem hEap
  calc ε / 64 * X = ε * X / 64 := by ring
    _ ≤ _ := hd
theorem erdos_456_parts_i_false : ¬ Statement_i := by
  obtain ⟨c, hc, hev⟩ := main_density
  refine disproof_of_density (fun n ↦ m n = p n) (fun n h ↦ h) ⟨c, hc, ?_⟩
  refine hev.frequently.mono ?_
  intro x hx
  convert hx using 3
end Erdos456Final
end

end
