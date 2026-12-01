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

section

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta
namespace Erdos456BT
open Finset Erdos456TwoForm Erdos456Sieve
lemma dvd_iff_mod_root (m d k : ℕ) (hd : 0 < d) (hc : Nat.Coprime m d) :
    d ∣ m * k + 1 ↔ k % d = (-((m : ZMod d)⁻¹)).val := by
  haveI : NeZero d := ⟨hd.ne'⟩
  have hinv : (m : ZMod d) * (m : ZMod d)⁻¹ = 1 := ZMod.coe_mul_inv_eq_one m hc
  constructor
  · intro h
    have h0 : ((m * k + 1 : ℕ) : ZMod d) = 0 := (CharP.cast_eq_zero_iff (ZMod d) d _).mpr h
    push_cast at h0
    have hk : (k : ZMod d) = -((m : ZMod d)⁻¹) := by
      linear_combination ((m : ZMod d)⁻¹) * h0 - (k : ZMod d) * hinv
    rw [← hk, ZMod.val_natCast]
  · intro h
    apply (CharP.cast_eq_zero_iff (ZMod d) d _).mp
    have hk : (k : ZMod d) = -((m : ZMod d)⁻¹) := by
      rw [← ZMod.natCast_mod k d, h, ZMod.natCast_zmod_val]
    push_cast
    rw [hk]
    linear_combination (-1 : ZMod d) * hinv
lemma count1 (m d K : ℕ) (hd : 0 < d) (hc : Nat.Coprime m d) :
    |((((range K).filter (fun k ↦ d ∣ m * k + 1)).card : ℕ) : ℝ) - K / d| ≤ 1 := by
  classical
  set r0 := (-((m : ZMod d)⁻¹)).val with hr0
  haveI : NeZero d := ⟨hd.ne'⟩
  have hr0d : r0 < d := ZMod.val_lt _
  have hset : (range K).filter (fun k ↦ d ∣ m * k + 1) = (range K).filter (fun k ↦ k % d = r0) := by
    ext k; simp only [mem_filter]; rw [dvd_iff_mod_root m d k hd hc]
  have hclass : ((range K).filter (fun k ↦ k % d = r0)).card = K / d +
      (if r0 % d < K % d then 1 else 0) := by
    rw [← Nat.count_modEq_card (b := K) (hr := hd) r0, Nat.count_eq_card_filter_range]
    congr 1
    ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hr0d]
  rw [hset, hclass]
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((K / d : ℕ) : ℝ) ≤ (K : ℝ) / d := by
    rw [le_div_iff₀ hdR]; exact_mod_cast Nat.div_mul_le_self K d
  have h2 : (K : ℝ) / d < ((K / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hdR]
    have h' : (K : ℝ) < ((K / d : ℕ) : ℝ) * d + d := by exact_mod_cast Nat.lt_div_mul_add (a := K) hd
    nlinarith
  rw [abs_le]
  split_ifs <;> push_cast <;> constructor <;> linarith
noncomputable def sieve1 (m K W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) : SelbergSieve where
  support := (range K).image (fun k ↦ m * k + 1)
  prodPrimes := P W E
  prodPrimes_squarefree := P_squarefree W E
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := K
  nu := (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ ↦ by
    simp [if_neg hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  level := (W : ℝ) ^ 2
  one_le_level := (dummy W hW).one_le_level
lemma nu1_apply {n : ℕ} (hn : n ≠ 0) (m K W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) :
    (sieve1 m K W E hE hW).toBoundingSieve.nu n = 1 / n := by
  show ((ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id) n = 1 / n
  simp [ArithmeticFunction.pdiv_apply, hn]
lemma boundingSum1_eq (m K W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) :
    SelbergSieve.selbergBoundingSum (sieve1 m K W E hE hW) = oneSum (P W E) W := by
  unfold SelbergSieve.selbergBoundingSum oneSum divUpTo
  rw [sum_filter]
  apply sum_congr rfl
  intro l hl
  have hsq : Squarefree l := (P_squarefree W E).squarefree_of_dvd (Nat.dvd_of_mem_divisors hl)
  have hg : SelbergSieve.selbergTerms (sieve1 m K W E hE hW).toBoundingSieve l = 1 / l.totient :=
    dummy_g hW hsq
  rw [hg]
  have hlev : SelbergSieve.level (self := sieve1 m K W E hE hW) = (W : ℝ) ^ 2 := rfl
  rw [hlev]
  congr 1
  push_cast
  apply propext
  constructor
  · intro h; exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h
  · intro h; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) 2
lemma f1_injOn (m K : ℕ) (hm : 1 ≤ m) : Set.InjOn (fun k ↦ m * k + 1) (range K : Set ℕ) := by
  intro a _ b _ h
  simp only at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)
lemma rem1_le (m K W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) (hm : 1 ≤ m) (hmE : m ∣ E)
    {d : ℕ} (hd : d ∣ P W E) :
    |BoundingSieve.rem (s := (sieve1 m K W E hE hW).toBoundingSieve) d| ≤ 1 := by
  classical
  have hsq : Squarefree d := (P_squarefree W E).squarefree_of_dvd hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hcop : Nat.Coprime m d := by
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp hpd hpm
    have hpS : p ∈ siftPrimes W E := by
      rw [← primeFactors_P]; exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, P_ne_zero W E⟩
    exact (mem_filter.mp hpS).2.2 (hpm.trans hmE)
  have happrox := count1 m d K hd0 hcop
  have hmult : BoundingSieve.multSum (s := (sieve1 m K W E hE hW).toBoundingSieve) d =
      (((range K).filter (fun k ↦ d ∣ m * k + 1)).card : ℝ) := by
    simp only [BoundingSieve.multSum, sieve1]
    rw [sum_image (fun a ha b hb h ↦ f1_injOn m K hm ha hb h), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
  simp only [BoundingSieve.rem]
  rw [hmult, nu1_apply hd0.ne' m K W E hE hW]
  have : (BoundingSieve.totalMass (self := (sieve1 m K W E hE hW).toBoundingSieve)) = K := rfl
  rw [this]
  convert happrox using 2
  ring
theorem bt_lite (m K W E : ℕ) (hE : 6 ∣ E) (hE0 : E ≠ 0) (hmE : m ∣ E) (hm : 1 ≤ m) (hW : 2 ≤ W) :
    (((range K).filter (fun k ↦ (m * k + 1).Prime)).card : ℝ) ≤
      F E * K / Real.log W + (W : ℝ) ^ 2 * (1 + Real.log ((W : ℝ) ^ 2)) ^ 3 + (W + 1) := by
  classical
  have hW1 : 1 ≤ W := by omega
  set s := sieve1 m K W E hE hW1 with hs
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlog : 0 < Real.log W := Real.log_pos (by linarith)
  have hF := F_pos hE0
  have hone := oneSum_ge W E hW1 hE0
  have hS : Real.log W / F E ≤ SelbergSieve.selbergBoundingSum s := by
    rw [hs, boundingSum1_eq]; exact hone
  have hSpos : 0 < SelbergSieve.selbergBoundingSum s := lt_of_lt_of_le (by positivity) hS
  have hmain : (K : ℝ) / SelbergSieve.selbergBoundingSum s ≤ F E * K / Real.log W := by
    calc (K : ℝ) / SelbergSieve.selbergBoundingSum s ≤ K / (Real.log W / F E) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = F E * K / Real.log W := by field_simp
  have hy : (1 : ℝ) ≤ (W : ℝ) ^ 2 := one_le_pow₀ (by linarith)
  have herr : (∑ d ∈ (P W E).divisors, if (d : ℝ) ≤ (W : ℝ) ^ 2 then
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0) ≤
      (W : ℝ) ^ 2 * (1 + Real.log ((W : ℝ) ^ 2)) ^ 3 := by
    calc _ ≤ ∑ d ∈ (P W E).divisors, if (d : ℝ) ≤ (W : ℝ) ^ 2 then
            ((3 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors d else 0 := by
          apply sum_le_sum
          intro d hd
          split_ifs
          · have hr := rem1_le m K W E hE hW1 hm hmE (Nat.dvd_of_mem_divisors hd)
            have h3 : (0 : ℝ) ≤ 3 ^ ArithmeticFunction.cardDistinctFactors d := by positivity
            push_cast
            calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
                  |BoundingSieve.rem (s := s.toBoundingSieve) d|
                ≤ 3 ^ ArithmeticFunction.cardDistinctFactors d * 1 := by gcongr
              _ = _ := mul_one _
          · exact le_rfl
      _ ≤ _ := Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow _ hy (P_squarefree W E)
  have hsel := SelbergSieve.selberg_bound_simple s
  have hcop : ∀ q, q.Prime → W < q → Nat.Coprime (P W E) q := by
    intro q hq hWq
    rw [Nat.coprime_comm]
    apply (Nat.Prime.coprime_iff_not_dvd hq).mpr
    intro hqP
    have : q ∈ siftPrimes W E := by
      rw [← primeFactors_P]; exact Nat.mem_primeFactors.mpr ⟨hq, hqP, P_ne_zero W E⟩
    simp only [siftPrimes, mem_filter, mem_range] at this
    omega
  have hsift : BoundingSieve.siftedSum (s := s.toBoundingSieve) =
      (((range K).filter (fun k ↦ Nat.Coprime (P W E) (m * k + 1))).card : ℝ) := by
    simp only [BoundingSieve.siftedSum, hs, sieve1]
    rw [sum_image (fun a ha b hb h ↦ f1_injOn m K hm ha hb h), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
  have hcount : ((range K).filter (fun k ↦ (m * k + 1).Prime)).card ≤
      (W + 1) + ((range K).filter (fun k ↦ Nat.Coprime (P W E) (m * k + 1))).card := by
    calc _ ≤ ((range K).filter (fun k ↦ k ≤ W) ∪
            (range K).filter (fun k ↦ Nat.Coprime (P W E) (m * k + 1))).card := by
          apply card_le_card
          intro k hk
          simp only [mem_filter, mem_union] at hk ⊢
          by_cases hkW : k ≤ W
          · exact Or.inl ⟨hk.1, hkW⟩
          · right
            exact ⟨hk.1, hcop _ hk.2 (by nlinarith)⟩
      _ ≤ ((range K).filter (fun k ↦ k ≤ W)).card +
            ((range K).filter (fun k ↦ Nat.Coprime (P W E) (m * k + 1))).card := card_union_le _ _
      _ ≤ _ := by
          apply Nat.add_le_add_right
          calc ((range K).filter (fun k ↦ k ≤ W)).card ≤ (range (W + 1)).card := by
                apply card_le_card
                intro k hk
                simp only [mem_filter, mem_range] at hk ⊢
                omega
            _ = W + 1 := card_range (W + 1)
  have hcountR : (((range K).filter (fun k ↦ (m * k + 1).Prime)).card : ℝ) ≤
      (W + 1) + BoundingSieve.siftedSum (s := s.toBoundingSieve) := by
    rw [hsift]; exact_mod_cast hcount
  have hX : BoundingSieve.totalMass (self := s.toBoundingSieve) = K := rfl
  have hlev : SelbergSieve.level (self := s) = (W : ℝ) ^ 2 := rfl
  have hP : BoundingSieve.prodPrimes (self := s.toBoundingSieve) = P W E := rfl
  rw [hX, hlev, hP] at hsel
  linarith [hsel, herr, hmain, hcountR]
end Erdos456BT
namespace Erdos456Goldfeld
open Finset
def Qset (b X : ℕ) : Finset ℕ := (range X).filter (fun n ↦ 1 ≤ n ∧ (b * n + 1).Prime)
lemma log_sum_identity (b X : ℕ) :
    ∑ n ∈ Qset b X, Real.log n =
      ∑ d ∈ Icc 1 X, ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) := by
  classical
  have h1 : ∀ n ∈ Qset b X, Real.log n = ∑ d ∈ Icc 1 X, if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
    intro n hn
    obtain ⟨hnX, hn1, _⟩ := by simpa [Qset] using hn
    rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hnX.le⟩, hd⟩
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
lemma card_dvd_eq_piN (b X d : ℕ) (hb : 1 ≤ b) (hd : 1 ≤ d) :
    (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) = LeanLab.PNTPort.BVMax.piN (b * X) (b * d) 1 := by
  classical
  unfold LeanLab.PNTPort.BVMax.piN
  congr 1
  apply card_bij (fun n _ ↦ b * n + 1)
  · intro n hn
    simp only [Qset, mem_filter, mem_range] at hn
    obtain ⟨⟨hnX, hn1, hp⟩, k, rfl⟩ := hn
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, ?_⟩, ?_, hp⟩
    · have : b * (d * k) + 1 ≤ b * X := by
        have : d * k + 1 ≤ X := hnX
        nlinarith
      exact this
    · rw [show b * (d * k) + 1 = 1 + (b * d) * k by ring, Nat.add_mul_mod_self_left]
  · intro a _ c _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)
  · intro p hp
    simp only [mem_filter, mem_Icc] at hp
    obtain ⟨⟨hp1, hpX⟩, hmod, hpr⟩ := hp
    have hdvd : b * d ∣ p - 1 := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    obtain ⟨k, hk⟩ := hdvd
    have hp2 := hpr.two_le
    refine ⟨d * k, ?_, ?_⟩
    · simp only [Qset, mem_filter, mem_range]
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, mul_zero] at hk; omega
        · exact h
      have hp' : b * (d * k) + 1 = p := by rw [← mul_assoc, ← hk]; omega
      refine ⟨⟨?_, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hp' ▸ hpr⟩,
        dvd_mul_right d k⟩
      by_contra hc
      push_neg at hc
      have : b * X ≤ b * (d * k) := Nat.mul_le_mul_left b hc
      omega
    · show b * (d * k) + 1 = p
      rw [← mul_assoc, ← hk]; omega
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset
lemma vM_nonneg (n : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
lemma sum_log_eq (D : ℕ) : ∑ n ∈ Icc 1 D, Real.log n = ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * ((D / d : ℕ) : ℝ) := by
  classical
  have h1 : ∀ n ∈ Icc 1 D, Real.log n = ∑ d ∈ Icc 1 D, if d ∣ n then ArithmeticFunction.vonMangoldt d else 0 := by
    intro n hn
    obtain ⟨hn1, hnD⟩ := mem_Icc.mp hn
    rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hnD⟩, hd⟩
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have : (Icc 1 D).filter (fun n ↦ d ∣ n) = (Ioc 0 D).filter (fun n ↦ d ∣ n) := by
    congr 1
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]
theorem sum_vM_div_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / d ≤ Real.log D + (Real.log 4 + 4) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hlog : ∑ n ∈ Icc 1 D, Real.log n ≤ D * Real.log D := by
    calc ∑ n ∈ Icc 1 D, Real.log n ≤ ∑ _n ∈ Icc 1 D, Real.log D := by
          apply sum_le_sum
          intro n hn
          obtain ⟨hn1, hnD⟩ := mem_Icc.mp hn
          exact Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnD)
      _ = D * Real.log D := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  have hpsi : ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d ≤ (Real.log 4 + 4) * D := by
    have := Chebyshev.psi_le_const_mul_self (x := (D : ℝ)) hDR.le
    rw [Chebyshev.psi, Nat.floor_natCast] at this
    have e : Icc 1 D = Ioc 0 D := by ext n; simp [mem_Icc, mem_Ioc]; omega
    rw [e]; exact this
  have hfl : ∀ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * ((D : ℝ) / d - 1) ≤ ArithmeticFunction.vonMangoldt d * ((D / d : ℕ) : ℝ) := by
    intro d hd
    have hd1 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    apply mul_le_mul_of_nonneg_left _ (vM_nonneg d)
    have h1 : (D : ℝ) < ((D / d : ℕ) : ℝ) * d + d := by
      exact_mod_cast Nat.lt_div_mul_add (a := D) (mem_Icc.mp hd).1
    rw [div_sub_one hd1.ne', div_le_iff₀ hd1]
    linarith
  have hsum := sum_le_sum hfl
  rw [← sum_log_eq] at hsum
  have e2 : ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * ((D : ℝ) / d - 1) =
      D * ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / d - ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d := by
    rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro d _; ring
  rw [e2] at hsum
  have : (D : ℝ) * ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / d ≤ D * (Real.log D + (Real.log 4 + 4)) := by nlinarith
  exact le_of_mul_le_mul_left this hDR
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset
noncomputable def T32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹
lemma summable32 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
  Real.summable_nat_rpow_inv.mpr (by norm_num)
lemma log_div_sq_le (p : ℕ) (hp : 1 ≤ p) : Real.log p / (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hl := Real.log_le_rpow_div (x := (p : ℝ)) hp0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  have e : (p : ℝ) ^ 2 = (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hp0, ← Real.rpow_natCast]; norm_num
  have h12 : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have h32 : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := by positivity
  rw [e, div_le_iff₀ (by positivity)]
  have : 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ)) =
      2 * (p : ℝ) ^ (1 / 2 : ℝ) := by field_simp
  rw [this]
  linarith
lemma sum_primes_log_div_sq (D : ℕ) : ∑ p ∈ Nat.primesLE D, Real.log p / (p : ℝ) ^ 2 ≤ 2 * T32 := by
  calc ∑ p ∈ Nat.primesLE D, Real.log p / (p : ℝ) ^ 2
      ≤ ∑ p ∈ Nat.primesLE D, 2 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        sum_le_sum (fun p hp ↦ log_div_sq_le p (Nat.mem_primesLE.mp hp).2.one_le)
    _ = 2 * ∑ p ∈ Nat.primesLE D, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_sum]
    _ ≤ 2 * T32 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact summable32.sum_le_tsum _ (fun i _ ↦ by positivity)
lemma inv_phi_le (d : ℕ) (hd : IsPrimePow d) :
    1 / ((d.totient : ℕ) : ℝ) ≤ 1 / (d : ℝ) + 2 / ((d.minFac : ℝ) * d) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hd
  rw [Nat.Prime.pow_minFac hp hk.ne', Nat.totient_prime_pow hp hk]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : (0 : ℝ) < (p : ℝ) ^ j := by positivity
  push_cast [Nat.cast_sub hp.one_le]
  rw [pow_succ]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by nlinarith) (by positivity)]
  have : (0 : ℝ) < (p : ℝ) ^ j * (p : ℝ) ^ j := by positivity
  nlinarith [mul_pos this (show (0 : ℝ) < p - 1 by linarith)]
theorem sum_vM_div_phi_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / ((d.totient : ℕ) : ℝ) ≤ Real.log D + (Real.log 4 + 4 + 8 * T32) := by
  classical
  have hpt : ∀ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / ((d.totient : ℕ) : ℝ) ≤
      ArithmeticFunction.vonMangoldt d / d + (if IsPrimePow d then 2 * ArithmeticFunction.vonMangoldt d / ((d.minFac : ℝ) * d) else 0) := by
    intro d hd
    split_ifs with h
    · have := inv_phi_le d h
      have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := d)
      calc ArithmeticFunction.vonMangoldt d / ((d.totient : ℕ) : ℝ) = ArithmeticFunction.vonMangoldt d * (1 / ((d.totient : ℕ) : ℝ)) := by ring
        _ ≤ ArithmeticFunction.vonMangoldt d * (1 / (d : ℝ) + 2 / ((d.minFac : ℝ) * d)) := mul_le_mul_of_nonneg_left this h0
        _ = _ := by ring
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]; simp
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  have h1 := sum_vM_div_le D hD
  have h2 : ∑ d ∈ Icc 1 D, (if IsPrimePow d then 2 * ArithmeticFunction.vonMangoldt d / ((d.minFac : ℝ) * d) else 0) ≤ 8 * T32 := by
    rw [← sum_filter]
    have hinj := Erdos456D.sum_le_of_exists_inj (D := (Icc 1 D).filter IsPrimePow)
      (X := Nat.primesLE D ×ˢ Icc 1 D) (fun d ↦ 2 * ArithmeticFunction.vonMangoldt d / ((d.minFac : ℝ) * d))
      (fun x : ℕ × ℕ ↦ 2 * Real.log x.1 / ((x.1 : ℝ) * (x.1 : ℝ) ^ x.2)) (fun x ↦ x.1 ^ x.2)
      (fun x _ ↦ by positivity) (by
        intro d hd
        obtain ⟨hdI, hpp⟩ := mem_filter.mp hd
        obtain ⟨hd1, hdD⟩ := mem_Icc.mp hdI
        obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
        refine ⟨(p, k), ?_, rfl, ?_⟩
        · simp only [mem_product, Nat.mem_primesLE, mem_Icc]
          have hpk : p ≤ p ^ k := Nat.le_self_pow hk.ne' p
          have hkk : k < p ^ k := Nat.lt_pow_self hp.one_lt
          exact ⟨⟨hpk.trans hdD, hp⟩, hk, by omega⟩
        · simp only
          rw [Nat.Prime.pow_minFac hp hk.ne', ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
            ArithmeticFunction.vonMangoldt_apply_prime hp]
          push_cast; exact le_rfl)
    refine hinj.trans ?_
    rw [sum_product]
    calc ∑ p ∈ Nat.primesLE D, ∑ k ∈ Icc 1 D, 2 * Real.log p / ((p : ℝ) * (p : ℝ) ^ k)
        ≤ ∑ p ∈ Nat.primesLE D, 4 * (Real.log p / (p : ℝ) ^ 2) := by
          apply sum_le_sum
          intro p hp
          have hpp := (Nat.mem_primesLE.mp hp).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
          have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
          have hr1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
          have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := D + 1) hr0 hr1
          have e : ∀ k ∈ Icc 1 D, 2 * Real.log p / ((p : ℝ) * (p : ℝ) ^ k) =
              (2 * Real.log p / p) * (1 / (p : ℝ)) ^ k := by
            intro k _
            rw [one_div_pow]; field_simp
          rw [sum_congr rfl e, ← mul_sum]
          have hIcc : Icc 1 D = Ico 1 (D + 1) := rfl
          rw [hIcc]
          calc 2 * Real.log p / p * ∑ k ∈ Ico 1 (D + 1), (1 / (p : ℝ)) ^ k
              ≤ 2 * Real.log p / p * ((1 / (p : ℝ)) ^ 1 / (1 - 1 / p)) :=
                mul_le_mul_of_nonneg_left hg (by positivity)
            _ = 2 * Real.log p / (p * (p - 1)) := by field_simp
            _ ≤ 4 * (Real.log p / (p : ℝ) ^ 2) := by
                rw [div_le_iff₀ (by nlinarith)]
                have : 4 * (Real.log p / (p : ℝ) ^ 2) * (p * (p - 1)) = 4 * Real.log p * ((p - 1) / p) := by
                  field_simp
                rw [this]
                have : (1 : ℝ) / 2 ≤ (p - 1) / p := by rw [le_div_iff₀ (by linarith)]; linarith
                nlinarith
      _ = 4 * ∑ p ∈ Nat.primesLE D, Real.log p / (p : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ 4 * (2 * T32) := mul_le_mul_of_nonneg_left (sum_primes_log_div_sq D) (by norm_num)
      _ = 8 * T32 := by ring
  linarith
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset LeanLab.PNTPort.BVMax
lemma liN_nonneg (N : ℕ) : 0 ≤ liN N :=
  sum_nonneg (fun n _ ↦ by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast h)))
theorem small_range (b X D Q0 : ℕ) (hb : 1 ≤ b) (hDQ : b * D ≤ Q0) :
    ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * piN (b * X) (b * d) 1 ≤
      liN (b * X) / ((b.totient : ℕ) : ℝ) * ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / ((d.totient : ℕ) : ℝ) +
        Real.log Q0 * ∑ q ∈ Icc 1 Q0, |piN (b * X) q 1 - liN (b * X) / ((q.totient : ℕ) : ℝ)| := by
  classical
  set E : ℕ → ℝ := fun q ↦ |piN (b * X) q 1 - liN (b * X) / ((q.totient : ℕ) : ℝ)| with hE
  have hli := liN_nonneg (b * X)
  have hpt : ∀ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * piN (b * X) (b * d) 1 ≤
      liN (b * X) / ((b.totient : ℕ) : ℝ) * (ArithmeticFunction.vonMangoldt d / ((d.totient : ℕ) : ℝ)) + Real.log Q0 * E (b * d) := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := mem_Icc.mp hd
    have hv0 := ArithmeticFunction.vonMangoldt_nonneg (n := d)
    have hphib : (0 : ℝ) < (b.totient : ℕ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hphid : (0 : ℝ) < (d.totient : ℕ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hsup : ((b.totient : ℕ) : ℝ) * (d.totient : ℕ) ≤ ((b * d).totient : ℕ) := by
      exact_mod_cast Nat.totient_super_multiplicative b d
    have h1 : piN (b * X) (b * d) 1 ≤ liN (b * X) / (((b * d).totient : ℕ) : ℝ) + E (b * d) := by
      have := le_abs_self (piN (b * X) (b * d) 1 - liN (b * X) / (((b * d).totient : ℕ) : ℝ))
      simp only [hE]; linarith
    have h2 : liN (b * X) / (((b * d).totient : ℕ) : ℝ) ≤
        liN (b * X) / (((b.totient : ℕ) : ℝ) * (d.totient : ℕ)) :=
      div_le_div_of_nonneg_left hli (by positivity) hsup
    have hvlog : ArithmeticFunction.vonMangoldt d ≤ Real.log Q0 := by
      refine ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hd1) ?_)
      exact_mod_cast (show d ≤ Q0 by nlinarith)
    have hE0 : 0 ≤ E (b * d) := abs_nonneg _
    calc ArithmeticFunction.vonMangoldt d * piN (b * X) (b * d) 1
        ≤ ArithmeticFunction.vonMangoldt d * (liN (b * X) / (((b.totient : ℕ) : ℝ) * (d.totient : ℕ)) + E (b * d)) :=
          mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hv0
      _ = liN (b * X) / ((b.totient : ℕ) : ℝ) * (ArithmeticFunction.vonMangoldt d / ((d.totient : ℕ) : ℝ)) + ArithmeticFunction.vonMangoldt d * E (b * d) := by
          field_simp
      _ ≤ _ := by gcongr
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  apply _root_.add_le_add le_rfl
  have hQ0 : 0 ≤ Real.log Q0 := Real.log_natCast_nonneg Q0
  apply mul_le_mul_of_nonneg_left _ hQ0
  have hinj : Set.InjOn (fun d ↦ b * d) ↑(Icc 1 D) := by
    intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [← sum_image (f := E) hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    obtain ⟨hd1, hdD⟩ := mem_Icc.mp hd
    simp only [mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), by nlinarith⟩
  · intro _ _ _; exact abs_nonneg _
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset
def Gset (b X : ℕ) : Finset ℕ :=
  (Qset b X).filter (fun n ↦ ∃ P, P.Prime ∧ P ∣ n ∧ b * X < P ^ 2)
lemma card_dvd_le (b X d : ℕ) (hd : 1 ≤ d) :
    (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ (X : ℝ) / d := by
  classical
  have hsub : (Qset b X).filter (fun n ↦ d ∣ n) ⊆ (Ioc 0 X).filter (fun n ↦ d ∣ n) := by
    intro n hn
    simp only [Qset, mem_filter, mem_range, mem_Ioc] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2⟩
  have h := card_le_card hsub
  rw [Nat.Ioc_filter_dvd_card_eq_div] at h
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  calc (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast h
    _ ≤ (X : ℝ) / d := by rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self X d
theorem large_range (b X S : ℕ) (hb : 1 ≤ b) (hS : b * X < (S + 1) ^ 2) :
    ∑ d ∈ Icc (S + 1) X, ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤
      Real.log (b * X : ℕ) * (Gset b X).card +
        X * ∑ d ∈ (Icc (S + 1) X).filter (fun d ↦ IsPrimePow d ∧ ¬ d.Prime), ArithmeticFunction.vonMangoldt d / d := by
  classical

  have hsplit : ∀ d ∈ Icc (S + 1) X, ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) =
      (if d.Prime then Real.log d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) else 0) +
      (if IsPrimePow d ∧ ¬ d.Prime then ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) else 0) := by
    intro d _
    by_cases hp : d.Prime
    · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · by_cases hpp : IsPrimePow d
      · simp [hp, hpp]
      · simp [hp, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  rw [sum_congr rfl hsplit, sum_add_distrib]
  apply _root_.add_le_add
  ·
    rw [← sum_filter]
    have hswap : ∑ d ∈ (Icc (S + 1) X).filter Nat.Prime,
        Real.log d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) =
        ∑ n ∈ Qset b X, ∑ d ∈ (Icc (S + 1) X).filter Nat.Prime, if d ∣ n then Real.log d else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [hswap]
    have hpt : ∀ n ∈ Qset b X, (∑ d ∈ (Icc (S + 1) X).filter Nat.Prime, if d ∣ n then Real.log d else 0) ≤
        Real.log (b * X : ℕ) * (if n ∈ Gset b X then 1 else 0) := by
      intro n hn
      obtain ⟨hnX, hn1, _⟩ := by simpa [Qset] using hn
      rw [← sum_filter]
      by_cases hG : n ∈ Gset b X
      · simp only [hG, if_true, mul_one]

        have hcard : ((((Icc (S + 1) X).filter Nat.Prime).filter (fun d ↦ d ∣ n))).card ≤ 1 := by
          rw [card_le_one]
          intro P hP Q hQ
          simp only [mem_filter, mem_Icc] at hP hQ
          by_contra hne
          have hcop : Nat.Coprime P Q := (Nat.coprime_primes hP.1.2 hQ.1.2).mpr hne
          have hPQ : P * Q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hP.2 hQ.2
          have hle : P * Q ≤ n := Nat.le_of_dvd (by omega) hPQ
          have h1 : (S + 1) * (S + 1) ≤ P * Q := Nat.mul_le_mul hP.1.1.1 hQ.1.1.1
          have : b * X < n := by nlinarith
          nlinarith
        calc ∑ d ∈ ((Icc (S + 1) X).filter Nat.Prime).filter (fun d ↦ d ∣ n), Real.log d
            ≤ ∑ _d ∈ ((Icc (S + 1) X).filter Nat.Prime).filter (fun d ↦ d ∣ n), Real.log (b * X : ℕ) := by
              apply sum_le_sum
              intro d hd
              simp only [mem_filter, mem_Icc] at hd
              apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
              exact_mod_cast (show d ≤ b * X by nlinarith)
          _ = _ * Real.log (b * X : ℕ) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ 1 * Real.log (b * X : ℕ) := by
              apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              exact Real.log_natCast_nonneg _
          _ = _ := one_mul _
      · simp only [hG, if_false, mul_zero]
        have hempty : ((Icc (S + 1) X).filter Nat.Prime).filter (fun d ↦ d ∣ n) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro P hP
          simp only [mem_filter, mem_Icc] at hP
          apply hG
          simp only [Gset, mem_filter]
          refine ⟨hn, P, hP.1.2, hP.2, ?_⟩
          nlinarith [hP.1.1.1]
        rw [hempty, sum_empty]
    refine (sum_le_sum hpt).trans (le_of_eq ?_)
    rw [← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (Qset b X).filter (fun n ↦ n ∈ Gset b X) = Gset b X := by
      ext n; simp only [Gset, mem_filter]; tauto
    rw [this]
  ·
    rw [← sum_filter, mul_sum]
    apply sum_le_sum
    intro d hd
    have hd1 : 1 ≤ d := by simp only [mem_filter, mem_Icc] at hd; omega
    have := card_dvd_le b X d hd1
    have hv := ArithmeticFunction.vonMangoldt_nonneg (n := d)
    calc ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ ArithmeticFunction.vonMangoldt d * ((X : ℝ) / d) :=
          mul_le_mul_of_nonneg_left this hv
      _ = X * (ArithmeticFunction.vonMangoldt d / d) := by ring
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset
lemma sum_log_eq_log_factorial (D : ℕ) : ∑ n ∈ Icc 1 D, Real.log n = Real.log (D.factorial : ℝ) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    ring
theorem sum_vM_div_ge (D : ℕ) (hD : 1 ≤ D) : Real.log D - 1 ≤ ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / d := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hfac : (D : ℝ) * Real.log D - D ≤ Real.log (D.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (x := (D : ℝ)) hDR.le D
    have hf : (0 : ℝ) < D.factorial := by exact_mod_cast Nat.factorial_pos D
    rw [div_le_iff₀ hf] at h
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
    linarith
  have h1 := sum_log_eq D
  rw [sum_log_eq_log_factorial] at h1
  have h2 : ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * ((D / d : ℕ) : ℝ) ≤ D * ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / d := by
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    have : ((D / d : ℕ) : ℝ) ≤ (D : ℝ) / d := by
      rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self D d
    have hv := ArithmeticFunction.vonMangoldt_nonneg (n := d)
    calc ArithmeticFunction.vonMangoldt d * ((D / d : ℕ) : ℝ) ≤ ArithmeticFunction.vonMangoldt d * ((D : ℝ) / d) := mul_le_mul_of_nonneg_left this hv
      _ = D * (ArithmeticFunction.vonMangoldt d / d) := by ring
  have : (D : ℝ) * (Real.log D - 1) ≤ D * ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / d := by nlinarith
  exact le_of_mul_le_mul_left this hDR
lemma rpow_34_le (p : ℕ) (hp : 2 ≤ p) : ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ ≤ 3 / 4 := by
  have hp0 : (0 : ℝ) < p := by positivity
  set r := ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹
  have hr0 : 0 ≤ r := by positivity
  have h4 : r ^ 4 = ((p : ℝ) ^ 3)⁻¹ := by
    simp only [r, inv_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hp3 : (8 : ℝ) ≤ (p : ℝ) ^ 3 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith [sq_nonneg (p : ℝ)]
  have : r ^ 4 ≤ (3 / 4 : ℝ) ^ 4 := by
    rw [h4]
    calc ((p : ℝ) ^ 3)⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp3
      _ ≤ (3 / 4 : ℝ) ^ 4 := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) this
theorem pp_tail (S N : ℕ) (hS : 1 ≤ S) :
    ∑ d ∈ (Icc (S + 1) N).filter (fun d ↦ IsPrimePow d ∧ ¬ d.Prime), (1 : ℝ) / d ≤
      4 * T32 * ((S : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
  classical
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hSq : 0 < (S : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hpt : ∀ d ∈ (Icc (S + 1) N).filter (fun d ↦ IsPrimePow d ∧ ¬ d.Prime),
      (1 : ℝ) / d ≤ ((S : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ((d : ℝ) ^ (3 / 4 : ℝ))⁻¹ := by
    intro d hd
    have hdS : S + 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hle : (S : ℝ) ^ (1 / 4 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hS0.le (by exact_mod_cast (by omega : S ≤ d)) (by norm_num)
    have e : (1 : ℝ) / d = ((d : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ((d : ℝ) ^ (3 / 4 : ℝ))⁻¹ := by
      rw [← mul_inv, ← Real.rpow_add hd0]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hSq hle) (by positivity)
  refine (sum_le_sum hpt).trans ?_
  rw [← mul_sum, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hinj := Erdos456D.sum_le_of_exists_inj
    (D := (Icc (S + 1) N).filter (fun d ↦ IsPrimePow d ∧ ¬ d.Prime))
    (X := Nat.primesLE N ×ˢ Icc 2 N) (fun d ↦ ((d : ℝ) ^ (3 / 4 : ℝ))⁻¹)
    (fun x : ℕ × ℕ ↦ (((x.1 : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ x.2) (fun x ↦ x.1 ^ x.2)
    (fun x _ ↦ by positivity) (by
      intro d hd
      obtain ⟨hdI, hpp, hnp⟩ := mem_filter.mp hd
      obtain ⟨_, hdN⟩ := mem_Icc.mp hdI
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
      have hk2 : 2 ≤ k := by
        by_contra h
        have : k = 1 := by omega
        subst this; exact hnp (by simpa using hp)
      refine ⟨(p, k), ?_, rfl, ?_⟩
      · simp only [mem_product, Nat.mem_primesLE, mem_Icc]
        have hpk : p ≤ p ^ k := Nat.le_self_pow hk.ne' p
        have hkk : k < p ^ k := Nat.lt_pow_self hp.one_lt
        exact ⟨⟨hpk.trans hdN, hp⟩, hk2, by omega⟩
      · have e : (((p ^ k : ℕ) : ℝ) ^ (3 / 4 : ℝ))⁻¹ = (((p : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ k := by
          rw [inv_pow, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast ((p : ℝ) ^ (3 / 4 : ℝ)) k, ← Real.rpow_mul (by positivity), mul_comm]
        exact e.le)
  refine hinj.trans ?_
  rw [sum_product]
  calc ∑ p ∈ Nat.primesLE N, ∑ k ∈ Icc 2 N, (((p : ℝ) ^ (3 / 4 : ℝ))⁻¹) ^ k
      ≤ ∑ p ∈ Nat.primesLE N, 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        apply sum_le_sum
        intro p hp
        have hpp := (Nat.mem_primesLE.mp hp).2
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        set r := ((p : ℝ) ^ (3 / 4 : ℝ))⁻¹ with hr
        have hr0 : 0 ≤ r := by positivity
        have hr34 := rpow_34_le p hpp.two_le
        have hr1 : r < 1 := by linarith
        have hg := geom_sum_Ico_le_of_lt_one (m := 2) (n := N + 1) hr0 hr1
        have hIcc : Icc 2 N = Ico 2 (N + 1) := rfl
        rw [hIcc]
        have hr2 : r ^ 2 = ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [hr, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
        calc ∑ k ∈ Ico 2 (N + 1), r ^ k ≤ r ^ 2 / (1 - r) := hg
          _ ≤ r ^ 2 / (1 / 4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
          _ = 4 * ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hr2]; ring
    _ = 4 * ∑ p ∈ Nat.primesLE N, ((p : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_sum]
    _ ≤ 4 * T32 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact summable32.sum_le_tsum _ (fun i _ ↦ by positivity)
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset Erdos456Avg
lemma sum_Icc_inv_mul_pred_le (n : ℕ) : ∑ m ∈ Icc 2 n, (1 : ℝ) / ((m : ℝ) * (m - 1)) ≤ 1 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · rw [Icc_eq_empty (by omega)]; simp
  have key : ∀ N : ℕ, 2 ≤ N → ∑ m ∈ Icc 2 N, (1 : ℝ) / ((m : ℝ) * (m - 1)) = 1 - 1 / N := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => norm_num
    | succ N hN ih =>
      rw [sum_Icc_succ_top (by omega), ih]
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have hN0 : (N : ℝ) ≠ 0 := by linarith
      have hN1 : (N : ℝ) + 1 ≠ 0 := by linarith
      push_cast
      rw [show (N : ℝ) + 1 - 1 = N by ring]
      field_simp
      ring
  rw [key n h]
  have : (0 : ℝ) ≤ 1 / n := by positivity
  linarith
theorem U_le_e (n : ℕ) (hn : 1 ≤ n) :
    U n ≤ Real.exp 1 * ((n : ℝ) / ((n.totient : ℕ) : ℝ)) := by
  classical
  have hφ : (0 : ℝ) < (n.totient : ℕ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hratio : (n : ℝ) / ((n.totient : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have h := Nat.totient_mul_prod_primeFactors n
    have hc : ((n.totient : ℕ) : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
        (n : ℝ) * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      have := congrArg (fun t : ℕ ↦ (t : ℝ)) h
      push_cast at this
      rw [this]
      congr 1
      apply prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    have hp1 : ∀ p ∈ n.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := by
      intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith
    have hpos : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := prod_pos hp1
    rw [prod_div_distrib, div_eq_div_iff hφ.ne' hpos.ne']
    linear_combination -hc
  have hu : ∀ p ∈ n.primeFactors, u p = ((p : ℝ) / ((p : ℝ) - 1)) * (1 + 1 / ((p : ℝ) * (p - 1))) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold u
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    try ring
  unfold U
  rw [prod_congr rfl hu, prod_mul_distrib, hratio, mul_comm (Real.exp 1)]
  apply mul_le_mul_of_nonneg_left _ (by
    apply prod_nonneg; intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    apply div_nonneg <;> linarith)
  calc ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℝ) * (p - 1)))
      ≤ ∏ p ∈ n.primeFactors, Real.exp (1 / ((p : ℝ) * (p - 1))) := by
        apply prod_le_prod
        · intro p hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : 0 ≤ 1 / ((p : ℝ) * (p - 1)) := by apply div_nonneg zero_le_one; nlinarith
          linarith
        · intro p _
          linarith [Real.add_one_le_exp (1 / ((p : ℝ) * (p - 1)))]
    _ = Real.exp (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) * (p - 1))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        refine le_trans ?_ (sum_Icc_inv_mul_pred_le n)
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le, Nat.le_of_mem_primeFactors hp⟩
        · intro m hm _
          have : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
          apply div_nonneg zero_le_one; nlinarith
lemma card_dvd_le_bt (b X d : ℕ) (hd : 1 ≤ d) :
    ((Qset b X).filter (fun n ↦ d ∣ n)).card ≤
      ((range (X / d + 1)).filter (fun k ↦ ((b * d) * k + 1).Prime)).card := by
  classical
  apply card_le_card_of_injOn (fun n ↦ n / d)
  · intro n hn
    simp only [Qset, coe_filter, mem_filter, mem_range, Set.mem_setOf_eq] at hn ⊢
    obtain ⟨⟨hnX, _, hp⟩, k, rfl⟩ := hn
    rw [Nat.mul_div_cancel_left k (by omega)]
    refine ⟨?_, by rw [show b * d * k + 1 = b * (d * k) + 1 by ring]; exact hp⟩
    have : k ≤ X / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  · intro m hm n hn h
    simp only [Qset, coe_filter, mem_filter, Set.mem_setOf_eq] at hm hn
    obtain ⟨_, k, rfl⟩ := hm
    obtain ⟨_, l, rfl⟩ := hn
    simp only at h
    rw [Nat.mul_div_cancel_left k (by omega), Nat.mul_div_cancel_left l (by omega)] at h
    rw [h]
theorem gap_range (b X D S W : ℕ) (hb : 1 ≤ b) (hD : 1 ≤ D) (hDS : D ≤ S) (hW : 2 ≤ W) :
    ∑ d ∈ Icc (D + 1) S, ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤
      18 * Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ)) / Real.log W *
          (X * (Real.log S - Real.log D + Real.log 4 + 5) + (Real.log 4 + 4) * S) +
        (Real.log 4 + 4) * S * ((W : ℝ) ^ 2 * (1 + Real.log ((W : ℝ) ^ 2)) ^ 3 + (W + 1)) := by
  classical
  set R : ℝ := (W : ℝ) ^ 2 * (1 + Real.log ((W : ℝ) ^ 2)) ^ 3 + (W + 1) with hR
  set cb : ℝ := 18 * Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ)) / Real.log W with hcb
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlogW : 0 < Real.log W := Real.log_pos (by linarith)
  have hφb : (0 : ℝ) < (b.totient : ℕ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hcb0 : 0 ≤ cb := by rw [hcb]; positivity
  have hR0 : 0 ≤ R := by
    rw [hR]
    have : 0 ≤ Real.log ((W : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    positivity
  have hpt : ∀ d ∈ Icc (D + 1) S, ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤
      cb * (X * (ArithmeticFunction.vonMangoldt d / d) + ArithmeticFunction.vonMangoldt d) + ArithmeticFunction.vonMangoldt d * R := by
    intro d hd
    have hd1 : 1 ≤ d := by have := (mem_Icc.mp hd).1; omega
    have hv := ArithmeticFunction.vonMangoldt_nonneg (n := d)
    by_cases hpp : IsPrimePow d
    · have hbt := Erdos456BT.bt_lite (b * d) (X / d + 1) W (6 * (b * d)) (dvd_mul_right 6 _)
        (by positivity) (dvd_mul_left _ 6) (Nat.one_le_iff_ne_zero.mpr (by positivity)) hW
      have hc := card_dvd_le_bt b X d hd1
      have hcR : (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤
          ((range (X / d + 1)).filter (fun k ↦ ((b * d) * k + 1).Prime)).card := by exact_mod_cast hc

      have hF : Erdos456TwoForm.F (6 * (b * d)) ≤ 18 * Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ)) := by
        have h1 : Erdos456TwoForm.F (6 * (b * d)) ≤ U (6 * (b * d)) := F_le_U (by positivity)
        have h2 : U (6 * (b * d)) ≤ U 6 * (U b * U d) := by
          calc U (6 * (b * d)) ≤ U 6 * U (b * d) := U_mul_le (by norm_num) (by positivity)
            _ ≤ U 6 * (U b * U d) := by
                gcongr
                · exact U_nonneg 6
                · exact U_mul_le (by omega) (by omega)
        have h6 : U 6 ≤ 6 := by
          have h23 : U (2 * 3) ≤ U 2 * U 3 := U_mul_le (by norm_num) (by norm_num)
          have hU2 : U 2 = u 2 := by unfold U; rw [Nat.prime_two.primeFactors, prod_singleton]
          have hU3 : U 3 = u 3 := by unfold U; rw [Nat.prime_three.primeFactors, prod_singleton]
          rw [hU2, hU3] at h23
          have : u 2 * u 3 = 21 / 4 := by unfold u; norm_num
          norm_num at h23; linarith
        have hd3 : U d ≤ 3 := by
          obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
          unfold U; rw [Nat.primeFactors_prime_pow hk.ne' hp, prod_singleton]
          exact u_le_three hp.two_le
        have hbe := U_le_e b hb
        have hUb := U_nonneg b
        have hUd := U_nonneg d
        calc Erdos456TwoForm.F (6 * (b * d)) ≤ U 6 * (U b * U d) := h1.trans h2
          _ ≤ 6 * ((Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ))) * 3) := by gcongr
          _ = _ := by ring
      have hK : ((X / d + 1 : ℕ) : ℝ) ≤ (X : ℝ) / d + 1 := by
        push_cast
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        have : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := by
          rw [le_div_iff₀ hd0]; exact_mod_cast Nat.div_mul_le_self X d
        linarith
      have hFpos : 0 ≤ Erdos456TwoForm.F (6 * (b * d)) := le_of_lt (Erdos456TwoForm.F_pos (by positivity))
      have hcount : (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ cb * ((X : ℝ) / d + 1) + R := by
        refine hcR.trans (hbt.trans ?_)
        rw [hR, hcb]
        have : Erdos456TwoForm.F (6 * (b * d)) * ((X / d + 1 : ℕ) : ℝ) / Real.log W ≤
            18 * Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ)) / Real.log W * ((X : ℝ) / d + 1) := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hlogW.le
          exact mul_le_mul hF hK (by positivity) (by positivity)
        push_cast at this ⊢
        linarith
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
      calc ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) ≤ ArithmeticFunction.vonMangoldt d * (cb * ((X : ℝ) / d + 1) + R) :=
            mul_le_mul_of_nonneg_left hcount hv
        _ = cb * (X * (ArithmeticFunction.vonMangoldt d / d) + ArithmeticFunction.vonMangoldt d) + ArithmeticFunction.vonMangoldt d * R := by field_simp; try ring
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]; simp
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul]

  have hsplitS : ∑ d ∈ Icc (D + 1) S, ArithmeticFunction.vonMangoldt d / d = ∑ d ∈ Icc 1 S, ArithmeticFunction.vonMangoldt d / d - ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d / d := by
    have : Icc 1 S = Icc 1 D ∪ Icc (D + 1) S := by
      ext d; simp only [mem_Icc, mem_union]; omega
    rw [this, sum_union (by rw [disjoint_left]; intro d h1 h2; simp only [mem_Icc] at h1 h2; omega)]
    ring
  have hM1 := sum_vM_div_le S (by omega)
  have hM2 := sum_vM_div_ge D hD
  have hpsi : ∑ d ∈ Icc (D + 1) S, ArithmeticFunction.vonMangoldt d ≤ (Real.log 4 + 4) * S := by
    have h := Chebyshev.psi_le_const_mul_self (x := (S : ℝ)) (by positivity)
    rw [Chebyshev.psi, Nat.floor_natCast] at h
    refine le_trans ?_ h
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd; simp only [mem_Icc, mem_Ioc] at hd ⊢; omega
    · intro d _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  have hrange : ∑ d ∈ Icc (D + 1) S, ArithmeticFunction.vonMangoldt d / d ≤ Real.log S - Real.log D + Real.log 4 + 5 := by
    rw [hsplitS]; linarith
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have h1 : cb * (X * ∑ d ∈ Icc (D + 1) S, ArithmeticFunction.vonMangoldt d / d + ∑ d ∈ Icc (D + 1) S, ArithmeticFunction.vonMangoldt d) ≤
      cb * (X * (Real.log S - Real.log D + Real.log 4 + 5) + (Real.log 4 + 4) * S) := by
    apply mul_le_mul_of_nonneg_left _ hcb0
    have := mul_le_mul_of_nonneg_left hrange hX0
    linarith
  have h2 : (∑ d ∈ Icc (D + 1) S, ArithmeticFunction.vonMangoldt d) * R ≤ (Real.log 4 + 4) * S * R :=
    mul_le_mul_of_nonneg_right hpsi hR0
  linarith
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset LeanLab.PNTPort.BVMax
lemma sum_Q_log_eq_theta (b X : ℕ) (hb : 1 ≤ b) :
    ∑ n ∈ Qset b X, Real.log ((b * n + 1 : ℕ) : ℝ) = thetaN (b * X) b 1 := by
  classical
  unfold thetaN
  apply sum_bij (fun n _ ↦ b * n + 1)
  · intro n hn
    simp only [Qset, mem_filter, mem_range] at hn
    obtain ⟨hnX, hn1, hp⟩ := hn
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by nlinarith⟩, ?_, hp⟩
    rw [show b * n + 1 = 1 + b * n by ring, Nat.add_mul_mod_self_left]
  · intro a _ c _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)
  · intro p hp
    simp only [mem_filter, mem_Icc] at hp
    obtain ⟨⟨hp1, hpX⟩, hmod, hpr⟩ := hp
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    have hp2 := hpr.two_le
    refine ⟨k, ?_, by omega⟩
    simp only [Qset, mem_filter, mem_range]
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    refine ⟨?_, hk1, by rw [show b * k + 1 = p by omega]; exact hpr⟩
    by_contra hc
    push_neg at hc
    have : b * X ≤ b * k := Nat.mul_le_mul_left b hc
    omega
  · intro n _; rfl
lemma lhs_ge (b X : ℕ) (hb : 1 ≤ b) :
    thetaN (b * X) b 1 - ((Qset b X).card : ℝ) * Real.log (2 * b) ≤ ∑ n ∈ Qset b X, Real.log n := by
  rw [← sum_Q_log_eq_theta b X hb, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_le_sum
  intro n hn
  simp only [Qset, mem_filter, mem_range] at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2.1
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have : Real.log ((b * n + 1 : ℕ) : ℝ) ≤ Real.log (2 * b) + Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast; nlinarith
  linarith
theorem goldfeld_core (b X D S W Q0 : ℕ) (hb : 1 ≤ b) (hD : 1 ≤ D) (hDS : D ≤ S) (hSX : S ≤ X)
    (hDQ : b * D ≤ Q0) (hS : b * X < (S + 1) ^ 2) (hW : 2 ≤ W) :
    thetaN (b * X) b 1 - ((Qset b X).card : ℝ) * Real.log (2 * b) -
        liN (b * X) / ((b.totient : ℕ) : ℝ) * (Real.log D + (Real.log 4 + 4 + 8 * T32)) -
        Real.log Q0 * ∑ q ∈ Icc 1 Q0, |piN (b * X) q 1 - liN (b * X) / ((q.totient : ℕ) : ℝ)| -
        (18 * Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ)) / Real.log W *
            (X * (Real.log S - Real.log D + Real.log 4 + 5) + (Real.log 4 + 4) * S) +
          (Real.log 4 + 4) * S * ((W : ℝ) ^ 2 * (1 + Real.log ((W : ℝ) ^ 2)) ^ 3 + (W + 1))) -
        X * (Real.log X * (4 * T32 * ((S : ℝ) ^ (1 / 4 : ℝ))⁻¹)) ≤
      Real.log (b * X : ℕ) * (Gset b X).card := by
  classical
  have hid := log_sum_identity b X
  have hsplit : Icc 1 X = Icc 1 D ∪ (Icc (D + 1) S ∪ Icc (S + 1) X) := by
    ext d; simp only [mem_Icc, mem_union]; omega
  have hd1 : Disjoint (Icc 1 D) (Icc (D + 1) S ∪ Icc (S + 1) X) := by
    rw [disjoint_left]; intro d h1 h2; simp only [mem_Icc, mem_union] at h1 h2; omega
  have hd2 : Disjoint (Icc (D + 1) S) (Icc (S + 1) X) := by
    rw [disjoint_left]; intro d h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hd1, sum_union hd2] at hid

  have hsmall0 : ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * (((Qset b X).filter (fun n ↦ d ∣ n)).card : ℝ) =
      ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * piN (b * X) (b * d) 1 := by
    apply sum_congr rfl; intro d hd; rw [card_dvd_eq_piN b X d hb (mem_Icc.mp hd).1]
  have hsmall := small_range b X D Q0 hb hDQ
  have hM := sum_vM_div_phi_le D hD
  have hli := liN_nonneg (b * X)
  have hφb : (0 : ℝ) < (b.totient : ℕ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hsmall' : ∑ d ∈ Icc 1 D, ArithmeticFunction.vonMangoldt d * piN (b * X) (b * d) 1 ≤
      liN (b * X) / ((b.totient : ℕ) : ℝ) * (Real.log D + (Real.log 4 + 4 + 8 * T32)) +
        Real.log Q0 * ∑ q ∈ Icc 1 Q0, |piN (b * X) q 1 - liN (b * X) / ((q.totient : ℕ) : ℝ)| := by
    refine hsmall.trans ?_
    gcongr

  have hgap := gap_range b X D S W hb hD hDS hW

  have hlarge := large_range b X S hb hS
  have hS1 : 1 ≤ S := le_trans hD hDS
  have htail := pp_tail S X hS1
  have hpp : ∑ d ∈ (Icc (S + 1) X).filter (fun d ↦ IsPrimePow d ∧ ¬ d.Prime), ArithmeticFunction.vonMangoldt d / d ≤
      Real.log X * (4 * T32 * ((S : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
    calc ∑ d ∈ (Icc (S + 1) X).filter (fun d ↦ IsPrimePow d ∧ ¬ d.Prime), ArithmeticFunction.vonMangoldt d / d
        ≤ ∑ d ∈ (Icc (S + 1) X).filter (fun d ↦ IsPrimePow d ∧ ¬ d.Prime), Real.log X * (1 / (d : ℝ)) := by
          apply sum_le_sum
          intro d hd
          obtain ⟨hdI, _⟩ := mem_filter.mp hd
          obtain ⟨hd1, hdX⟩ := mem_Icc.mp hdI
          have hv : ArithmeticFunction.vonMangoldt d ≤ Real.log X :=
            ArithmeticFunction.vonMangoldt_le_log.trans
              (Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hdX))
          have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right hv (by positivity)
      _ = Real.log X * ∑ d ∈ (Icc (S + 1) X).filter (fun d ↦ IsPrimePow d ∧ ¬ d.Prime), (1 / (d : ℝ)) := by
          rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (Real.log_natCast_nonneg X)
  have hX0 : (0 : ℝ) ≤ X := by positivity
  have hlarge' := mul_le_mul_of_nonneg_left hpp hX0
  have hlhs := lhs_ge b X hb
  rw [hsmall0] at hid
  linarith
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset Filter Topology LeanLab.PNTPort.BVMax
lemma liN_le (N T : ℕ) (hT : 2 ≤ T) (hTN : T ≤ N) :
    liN N ≤ T / Real.log 2 + N / Real.log T := by
  classical
  unfold liN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlT : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun n ↦ n ≤ T)]
  apply _root_.add_le_add
  · calc ∑ n ∈ (Icc 1 N).filter (fun n ↦ n ≤ T), 1 / Real.log n
        ≤ ∑ _n ∈ (Icc 1 N).filter (fun n ↦ n ≤ T), 1 / Real.log 2 := by
          apply sum_le_sum
          intro n hn
          simp only [mem_filter, mem_Icc] at hn
          rcases Nat.lt_or_ge n 2 with h | h
          · have : n = 1 := by omega
            subst this; simp; positivity
          · exact one_div_le_one_div_of_le hl2 (Real.log_le_log (by norm_num) (by exact_mod_cast h))
      _ ≤ T / Real.log 2 := by
          rw [sum_const, nsmul_eq_mul, div_eq_mul_one_div (T : ℝ)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Icc 1 N).filter (fun n ↦ n ≤ T) ⊆ Icc 1 T := by
            intro n hn; simp only [mem_filter, mem_Icc] at hn ⊢; omega
          have := card_le_card this
          simp only [Nat.card_Icc, add_tsub_cancel_right] at this
          exact_mod_cast this
  · calc ∑ n ∈ (Icc 1 N).filter (fun n ↦ ¬ n ≤ T), 1 / Real.log n
        ≤ ∑ _n ∈ (Icc 1 N).filter (fun n ↦ ¬ n ≤ T), 1 / Real.log T := by
          apply sum_le_sum
          intro n hn
          simp only [mem_filter, mem_Icc] at hn
          exact one_div_le_one_div_of_le hlT (Real.log_le_log (by positivity) (by exact_mod_cast (by omega)))
      _ ≤ N / Real.log T := by
          rw [sum_const, nsmul_eq_mul, div_eq_mul_one_div (N : ℝ)]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := card_le_card (filter_subset (fun n ↦ ¬ n ≤ T) (Icc 1 N))
          simp only [Nat.card_Icc, add_tsub_cancel_right] at this
          exact_mod_cast this
lemma ev_polylog (k : ℕ) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, (1 + Real.log y) ^ k ≤ δ * y ^ s := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hs).bound (show 0 < δ / 2 ^ k by positivity)
  filter_upwards [h, eventually_ge_atTop (Real.exp 1)] with y hy hye
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hye
  have hl1 : 1 ≤ Real.log y := by rw [Real.le_log_iff_exp_le hy0]; exact hye
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at hy
  calc (1 + Real.log y) ^ k ≤ (2 * Real.log y) ^ k := by gcongr; linarith
    _ = 2 ^ k * Real.log y ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (δ / 2 ^ k * y ^ s) := by gcongr
    _ = δ * y ^ s := by field_simp
lemma ev_loglog (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, C * (1 + Real.log (1 + Real.log y)) ≤ δ * Real.log y := by
  have h1 := ev_polylog 1 (s := 1) (δ := δ / (2 * (|C| + 1))) one_pos (by positivity)
  have hcomp : Tendsto (fun y ↦ 1 + Real.log y) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 Real.tendsto_log_atTop
  filter_upwards [hcomp.eventually h1, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with y hy1 hy2
  simp only [pow_one, Real.rpow_one] at hy1
  have h0 : 0 ≤ 1 + Real.log (1 + Real.log y) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + Real.log y by linarith); linarith
  have hC1 : 0 < |C| + 1 := by positivity
  calc C * (1 + Real.log (1 + Real.log y)) ≤ (|C| + 1) * (1 + Real.log (1 + Real.log y)) := by
        nlinarith [le_abs_self C]
    _ ≤ (|C| + 1) * (δ / (2 * (|C| + 1)) * (1 + Real.log y)) := mul_le_mul_of_nonneg_left hy1 hC1.le
    _ = δ / 2 * (1 + Real.log y) := by field_simp
    _ ≤ δ * Real.log y := by nlinarith
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset Filter Topology LeanLab.PNTPort.BVMax
theorem ev_li_main (C : ℝ) (hC : 0 ≤ C) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ N : ℕ in atTop, liN N * (Real.log N / 2 + C) ≤ (1 / 2 + δ) * N := by
  set η : ℝ := δ / 4 with hη
  set κ : ℝ := (1 / 2 + δ / 2) * (1 - η) - 1 / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ, hη]; nlinarith
  have hη0 : 0 < η := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)

  have c1 : ∀ᶠ y : ℝ in atTop, 4 ≤ y ^ (1 - η) :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - η)).eventually (eventually_ge_atTop 4)
  have c2 : ∀ᶠ y : ℝ in atTop, (C + Real.log 2) / κ ≤ Real.log y :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have c3 := ev_polylog 1 (s := η) (δ := δ / 2 * Real.log 2 / (C + 1)) hη0 (by positivity)
  have c4 : ∀ᶠ y : ℝ in atTop, 1 ≤ y := eventually_ge_atTop 1
  have hall := (c1.and (c2.and (c3.and c4)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hall] with N hN
  obtain ⟨h1, h2, h3, h4⟩ := hN
  simp only [pow_one] at h3
  set L := Real.log N with hL
  set y : ℝ := (N : ℝ) ^ (1 - η) with hy
  have hN0 : (0 : ℝ) < N := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg h4
  set T := ⌊y⌋₊ with hT
  have hyT : y - 1 < T := Nat.sub_one_lt_floor y
  have hTy : (T : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hT2 : 2 ≤ T := by
    have : (2 : ℝ) < T := by linarith
    exact_mod_cast this.le
  have hyN : y ≤ N := by
    rw [hy]
    calc (N : ℝ) ^ (1 - η) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h4 (by linarith)
      _ = N := Real.rpow_one _
  have hTN : T ≤ N := by exact_mod_cast hTy.trans hyN
  have hli := liN_le N T hT2 hTN
  have hlogT : (1 - η) * L - Real.log 2 ≤ Real.log T := by
    have hT0 : (0 : ℝ) < T := by positivity
    have : y / 2 ≤ T := by linarith
    have h := Real.log_le_log (by positivity) this
    rw [Real.log_div (by positivity) (by norm_num), hy, Real.log_rpow hN0] at h
    linarith
  have hden : 0 < (1 - η) * L - Real.log 2 := by
    have : (C + Real.log 2) / κ * κ ≤ L * κ := mul_le_mul_of_nonneg_right h2 hκ0.le
    rw [div_mul_cancel₀ _ hκ0.ne'] at this
    nlinarith
  have hA : 0 ≤ L / 2 + C := by positivity

  have hB : L / 2 + C ≤ (1 / 2 + δ / 2) * ((1 - η) * L - Real.log 2) := by
    have : (C + Real.log 2) / κ * κ ≤ L * κ := mul_le_mul_of_nonneg_right h2 hκ0.le
    rw [div_mul_cancel₀ _ hκ0.ne'] at this
    rw [hκ] at this
    nlinarith
  have hpiece2 : (N : ℝ) / Real.log T * (L / 2 + C) ≤ (1 / 2 + δ / 2) * N := by
    have hlT : 0 < Real.log T := lt_of_lt_of_le hden hlogT
    rw [div_mul_eq_mul_div, div_le_iff₀ hlT]
    calc (N : ℝ) * (L / 2 + C) ≤ N * ((1 / 2 + δ / 2) * ((1 - η) * L - Real.log 2)) :=
          mul_le_mul_of_nonneg_left hB hN0.le
      _ ≤ N * ((1 / 2 + δ / 2) * Real.log T) := by gcongr
      _ = (1 / 2 + δ / 2) * N * Real.log T := by ring

  have hpiece1 : (T : ℝ) / Real.log 2 * (L / 2 + C) ≤ δ / 2 * N := by
    have h3' : L / 2 + C ≤ δ / 2 * Real.log 2 * (N : ℝ) ^ η := by
      have hle : L / 2 + C ≤ (C + 1) * (1 + L) := by nlinarith
      calc L / 2 + C ≤ (C + 1) * (1 + L) := hle
        _ ≤ (C + 1) * (δ / 2 * Real.log 2 / (C + 1) * (N : ℝ) ^ η) := by gcongr
        _ = δ / 2 * Real.log 2 * (N : ℝ) ^ η := by field_simp
    have hyy : y * (N : ℝ) ^ η = N := by
      rw [hy, ← Real.rpow_add hN0]; simp
    calc (T : ℝ) / Real.log 2 * (L / 2 + C) ≤ y / Real.log 2 * (δ / 2 * Real.log 2 * (N : ℝ) ^ η) := by
          gcongr
      _ = δ / 2 * (y * (N : ℝ) ^ η) := by field_simp
      _ = δ / 2 * N := by rw [hyy]
  calc liN N * (L / 2 + C) ≤ ((T : ℝ) / Real.log 2 + (N : ℝ) / Real.log T) * (L / 2 + C) :=
        mul_le_mul_of_nonneg_right hli hA
    _ = (T : ℝ) / Real.log 2 * (L / 2 + C) + (N : ℝ) / Real.log T * (L / 2 + C) := by ring
    _ ≤ δ / 2 * N + (1 / 2 + δ / 2) * N := _root_.add_le_add hpiece1 hpiece2
    _ = (1 / 2 + δ) * N := by ring
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Real
lemma final_alg (M X θ Qlb main bv gap e7 lG : ℝ) (hθ : M - X / 40 - X / 40 ≤ θ)
    (hQ : Qlb ≤ M / 40 + X / 40) (hmain : main ≤ 21 / 40 * M) (hbv : bv ≤ X / 40)
    (hgap : gap ≤ M / 40 + X / 40 + X / 40) (he7 : e7 ≤ X / 40) (hMX : X ≤ M)
    (hcore : θ - Qlb - main - bv - gap - e7 ≤ lG) : X / 4 ≤ lG := by linarith
lemma E1_le (K1 L E x X : ℝ) (hE : 0 ≤ E) (hx : 0 ≤ x) (hL : 0 ≤ L) (hX : 0 ≤ X)
    (h : |160 * K1| * L * E ≤ 1 / 4) (hxle : x ≤ X * L) : K1 * x * E ≤ X / 40 := by
  have h1 : |K1| * L * E ≤ 1 / 640 := by
    rw [abs_mul] at h; norm_num at h; nlinarith [abs_nonneg K1]
  calc K1 * x * E ≤ |K1| * x * E := by gcongr; exact le_abs_self K1
    _ ≤ |K1| * (X * L) * E := by gcongr
    _ = X * (|K1| * L * E) := by ring
    _ ≤ X * (1 / 640) := by gcongr
    _ ≤ X / 40 := by nlinarith
lemma E2_le (L x X : ℝ) (hL : 0 < L) (hx : 0 < x) (hX : 0 ≤ X) (hxle : x ≤ X * L)
    (h : (1 + L) ^ 2 ≤ 1 / 80 * Real.sqrt x) : 2 * Real.sqrt x * L ≤ X / 40 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hL2 : 80 * L ^ 2 ≤ Real.sqrt x := by nlinarith
  have : 2 * Real.sqrt x * L * (40 * L) ≤ x := by nlinarith
  have hXL : x / L ≤ X := by rw [div_le_iff₀ hL]; linarith
  have : 2 * Real.sqrt x * L ≤ x / (40 * L) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc 2 * Real.sqrt x * L ≤ x / (40 * L) := this
    _ = (x / L) / 40 := by field_simp
    _ ≤ X / 40 := by linarith
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Real
lemma Q_helper (Qc M X lW lb R r lX : ℝ) (hQc0 : 0 ≤ Qc) (hM : 0 ≤ M) (hlW : 0 < lW)
    (hQc : Qc ≤ 6 * Real.exp 1 * M / lW + R) (hlb0 : 0 ≤ lb)
    (hlb1 : lb ≤ 1 + Real.log (1 + lX)) (hlb2 : lb ≤ 1 + lX)
    (hlog : 240 * Real.exp 1 * (1 + Real.log (1 + lX)) ≤ lW)
    (hR0 : 0 ≤ R) (hR : R ≤ 3 * r ^ 2 * (1 + lX) ^ 3) (hlX : 0 ≤ lX)
    (hpoly : (1 + lX) ^ 4 ≤ r ^ 2 / (10 ^ 6 * Real.exp 1)) (hr8 : r ^ 8 = X) (hr : 3 ≤ r) :
    Qc * lb ≤ M / 40 + X / 40 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h1 : 6 * Real.exp 1 * M / lW * lb ≤ M / 40 := by
    have key : 6 * Real.exp 1 * M * lb ≤ M * lW / 40 := by
      calc 6 * Real.exp 1 * M * lb ≤ 6 * Real.exp 1 * M * (1 + Real.log (1 + lX)) := by gcongr
        _ = M * (240 * Real.exp 1 * (1 + Real.log (1 + lX))) / 40 := by ring
        _ ≤ M * lW / 40 := by gcongr
    calc 6 * Real.exp 1 * M / lW * lb = (6 * Real.exp 1 * M * lb) / lW := by ring
      _ ≤ (M * lW / 40) / lW := by gcongr
      _ = M / 40 := by field_simp
  have h2 : R * lb ≤ X / 40 := by
    have hA : (0 : ℝ) ≤ (1 + lX) ^ 3 := by positivity
    have : R * lb ≤ 3 * r ^ 2 * (1 + lX) ^ 3 * (1 + lX) := by
      apply mul_le_mul hR hlb2 hlb0 (by positivity)
    have h4 : 3 * r ^ 2 * (1 + lX) ^ 3 * (1 + lX) = 3 * r ^ 2 * (1 + lX) ^ 4 := by ring
    have h5 : 3 * r ^ 2 * (1 + lX) ^ 4 ≤ 3 * r ^ 2 * (r ^ 2 / (10 ^ 6 * Real.exp 1)) := by gcongr
    have h6 : 3 * r ^ 2 * (r ^ 2 / (10 ^ 6 * Real.exp 1)) ≤ r ^ 8 / 40 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (81 : ℝ) ≤ r ^ 4 := by
        have := pow_le_pow_left₀ (by norm_num) hr 4; norm_num at this; linarith
      have : r ^ 8 = r ^ 4 * r ^ 4 := by ring
      nlinarith
    rw [← hr8]; linarith
  calc Qc * lb ≤ (6 * Real.exp 1 * M / lW + R) * lb := mul_le_mul_of_nonneg_right hQc hlb0
    _ = 6 * Real.exp 1 * M / lW * lb + R * lb := by ring
    _ ≤ M / 40 + X / 40 := _root_.add_le_add h1 h2
lemma main_helper (li ph lD L C1 x : ℝ) (hli0 : 0 ≤ li) (hph : 0 < ph) (hD : lD ≤ L / 2)
    (hli : li * (L / 2 + C1) ≤ (1 / 2 + 1 / 40) * x) :
    li / ph * (lD + C1) ≤ 21 / 40 * (x / ph) := by
  have : li * (lD + C1) ≤ li * (L / 2 + C1) := by gcongr
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right hph]
  linarith
lemma bv_helper (lQ BVs K2 x X L : ℝ) (hlQ0 : 0 ≤ lQ) (hlQ : lQ ≤ L) (hBV0 : 0 ≤ BVs)
    (hBV : BVs ≤ K2 * x / L ^ 3) (hx : 0 ≤ x) (hxle : x ≤ X * L) (hX : 0 ≤ X)
    (hL : 40 * |K2| + 1 ≤ L) : lQ * BVs ≤ X / 40 := by
  have hL0 : 0 < L := by linarith [abs_nonneg K2]
  have h1 : lQ * BVs ≤ L * (|K2| * x / L ^ 3) := by
    apply mul_le_mul hlQ (hBV.trans ?_) hBV0 hL0.le
    gcongr; exact le_abs_self K2
  have h2 : L * (|K2| * x / L ^ 3) = |K2| * x / L ^ 2 := by field_simp
  have h3 : |K2| * x / L ^ 2 ≤ |K2| * (X * L) / L ^ 2 := by gcongr
  have h4 : |K2| * (X * L) / L ^ 2 = |K2| * X / L := by field_simp
  have h5 : |K2| * X / L ≤ X / 40 := by
    rw [div_le_div_iff₀ hL0 (by norm_num)]
    nlinarith [abs_nonneg K2]
  linarith
lemma gap_helper (bφ M X lW T1 S R r lX A B : ℝ) (hbφ1 : 0 ≤ bφ) (hbφX : bφ * X = M)
    (hbφ : bφ ≤ lX) (hlW : lX / 16 ≤ lW) (hlW0 : 0 < lW) (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hT1 : T1 ≤ (B + 10) * A) (hA : 0 ≤ A) (hB : 0 < B)
    (hlWA : 720 * Real.exp 1 * (B + 10) * A ≤ lW)
    (hS0 : 0 ≤ S) (hS : S ≤ r ^ 4 * (1 + lX)) (hR0 : 0 ≤ R) (hR : R ≤ 3 * r ^ 2 * (1 + lX) ^ 3)
    (hlX : 0 ≤ lX) (hpoly : (1 + lX) ^ 4 ≤ r ^ 2 / (10 ^ 6 * Real.exp 1)) (hr8 : r ^ 8 = X)
    (hr : 3 ≤ r) :
    18 * Real.exp 1 * bφ / lW * (X * T1 + (Real.log 4 + 4) * S) + (Real.log 4 + 4) * S * R ≤
      M / 40 + X / 40 + X / 40 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hl4 : Real.log 4 + 4 ≤ 6 := by
    have h := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num at h ⊢; linarith
  have hl40 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  have hr2 : (9 : ℝ) ≤ r ^ 2 := by nlinarith
  have hpow1 : 1 + lX ≤ r ^ 2 / (10 ^ 6 * Real.exp 1) := by
    have : (1 + lX) ≤ (1 + lX) ^ 4 := by
      have h1 : 1 ≤ 1 + lX := by linarith
      calc (1 + lX) = (1 + lX) ^ 1 := (pow_one _).symm
        _ ≤ (1 + lX) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    linarith

  have p1 : 18 * Real.exp 1 * bφ / lW * (X * T1) ≤ M / 40 := by
    have e : 18 * Real.exp 1 * bφ / lW * (X * T1) = 18 * Real.exp 1 * M * T1 / lW := by
      rw [← hbφX]; field_simp
    have key : 18 * Real.exp 1 * M * T1 ≤ M * lW / 40 := by
      calc 18 * Real.exp 1 * M * T1 ≤ 18 * Real.exp 1 * M * ((B + 10) * A) := by gcongr
        _ = M * (720 * Real.exp 1 * (B + 10) * A) / 40 := by ring
        _ ≤ M * lW / 40 := by gcongr
    rw [e]
    calc 18 * Real.exp 1 * M * T1 / lW ≤ (M * lW / 40) / lW := by gcongr
      _ = M / 40 := by field_simp

  have p2 : 18 * Real.exp 1 * bφ / lW * ((Real.log 4 + 4) * S) ≤ X / 40 := by
    have hq : bφ / lW ≤ 16 := by
      rw [div_le_iff₀ hlW0]; linarith
    have hS' : S ≤ r ^ 6 / (10 ^ 6 * Real.exp 1) := by
      calc S ≤ r ^ 4 * (1 + lX) := hS
        _ ≤ r ^ 4 * (r ^ 2 / (10 ^ 6 * Real.exp 1)) := by gcongr
        _ = r ^ 6 / (10 ^ 6 * Real.exp 1) := by ring
    calc 18 * Real.exp 1 * bφ / lW * ((Real.log 4 + 4) * S)
        = 18 * Real.exp 1 * (bφ / lW) * ((Real.log 4 + 4) * S) := by ring
      _ ≤ 18 * Real.exp 1 * 16 * (6 * (r ^ 6 / (10 ^ 6 * Real.exp 1))) := by gcongr
      _ = 1728 / 10 ^ 6 * r ^ 6 := by field_simp; try ring
      _ ≤ r ^ 8 / 40 := by nlinarith [pow_pos (show (0:ℝ) < r by linarith) 6]
      _ = X / 40 := by rw [hr8]

  have p3 : (Real.log 4 + 4) * S * R ≤ X / 40 := by
    calc (Real.log 4 + 4) * S * R ≤ 6 * (r ^ 4 * (1 + lX)) * (3 * r ^ 2 * (1 + lX) ^ 3) := by gcongr
      _ = 18 * r ^ 6 * (1 + lX) ^ 4 := by ring
      _ ≤ 18 * r ^ 6 * (r ^ 2 / (10 ^ 6 * Real.exp 1)) := by gcongr
      _ ≤ r ^ 8 / 40 := by
          have : 18 * r ^ 6 * (r ^ 2 / (10 ^ 6 * Real.exp 1)) = r ^ 8 * (18 / (10 ^ 6 * Real.exp 1)) := by
            field_simp; try ring
          rw [this]
          have : 18 / (10 ^ 6 * Real.exp 1) ≤ 1 / 40 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have := Real.add_one_le_exp (1 : ℝ); nlinarith
          nlinarith [pow_pos (show (0:ℝ) < r by linarith) 8]
      _ = X / 40 := by rw [hr8]
  have e : 18 * Real.exp 1 * bφ / lW * (X * T1 + (Real.log 4 + 4) * S) =
      18 * Real.exp 1 * bφ / lW * (X * T1) + 18 * Real.exp 1 * bφ / lW * ((Real.log 4 + 4) * S) := by ring
  linarith
lemma e7_helper (X lX T32' S r : ℝ) (hX : 0 ≤ X) (hlX : 0 ≤ lX) (hT : 0 ≤ T32') (hr : 3 ≤ r)
    (hS : r ^ 4 / 2 ≤ S) (h : 1 + lX ≤ 1 / (320 * T32' + 1) * r) :
    X * (lX * (4 * T32' * (S ^ (1 / 4 : ℝ))⁻¹)) ≤ X / 40 := by
  have hr0 : 0 < r := by linarith
  have hS0 : 0 < S := by have : 0 < r ^ 4 / 2 := by positivity
                         linarith
  have hS4 : r / 2 ≤ S ^ (1 / 4 : ℝ) := by
    have h1 : (r / 2) ^ 4 ≤ S := by nlinarith [pow_pos hr0 4]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    rwa [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  have hinv : (S ^ (1 / 4 : ℝ))⁻¹ ≤ 2 / r := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]; field_simp; linarith
  have h1 : lX * (4 * T32' * (S ^ (1 / 4 : ℝ))⁻¹) ≤ lX * (4 * T32' * (2 / r)) := by gcongr
  have h2 : lX * (4 * T32' * (2 / r)) ≤ 1 / 40 := by
    have hlx : lX ≤ r / (320 * T32' + 1) := by
      have : 1 / (320 * T32' + 1) * r = r / (320 * T32' + 1) := by ring
      linarith
    have : lX * (4 * T32' * (2 / r)) = 8 * T32' * lX / r := by field_simp; ring
    rw [this, div_le_div_iff₀ hr0 (by norm_num)]
    have : lX * (320 * T32' + 1) ≤ r := by rwa [le_div_iff₀ (by positivity)] at hlx
    nlinarith
  calc X * (lX * (4 * T32' * (S ^ (1 / 4 : ℝ))⁻¹)) ≤ X * (1 / 40) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hX
    _ = X / 40 := by ring
end Erdos456Goldfeld
namespace Erdos456Goldfeld
open Finset Filter Topology LeanLab.PNTPort.BVMax Real
lemma ev_log_exp_small' (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, |K| * Real.log x * Real.exp (-c * Real.sqrt (Real.log x)) ≤ 1 / 4 := by

  have h1 : Tendsto (fun t : ℝ ↦ (c * t) ^ 2 * Real.exp (-(c * t))) atTop (nhds 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hc)
  have h2 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (-c * t)) atTop (nhds 0) := by
    have := h1.const_mul (1 / c ^ 2)
    rw [mul_zero] at this
    refine this.congr (fun t ↦ ?_)
    rw [neg_mul]
    field_simp
  have h3 : Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have h4 := (h2.comp h3).const_mul |K|
  rw [mul_zero] at h4
  have h5 := h4.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [h5, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  simp only [Function.comp] at hx
  rw [Real.sq_sqrt (Real.log_nonneg hx1)] at hx
  linarith [hx, show |K| * (Real.log x * Real.exp (-c * Real.sqrt (Real.log x))) =
    |K| * Real.log x * Real.exp (-c * Real.sqrt (Real.log x)) by ring]
lemma LB_fact (L B sx : ℝ) (nB : ℕ) (hL : 0 < L) (hB : 0 < B) (hnB : B + 1 ≤ nB)
    (hy4 : (1 + L) ^ nB ≤ 1 / 8 * sx) : L ^ B * (1 + L) * 8 ≤ sx := by
  have h1 : L ^ B ≤ (1 + L) ^ B := Real.rpow_le_rpow hL.le (by linarith) hB.le
  have h2 : (1 + L) ^ B * (1 + L) ≤ (1 + L) ^ (nB : ℝ) := by
    rw [← Real.rpow_add_one (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hnB
  rw [Real.rpow_natCast] at h2
  have h0 : 0 ≤ L ^ B := Real.rpow_nonneg hL.le B
  have : L ^ B * (1 + L) ≤ (1 + L) ^ B * (1 + L) := mul_le_mul_of_nonneg_right h1 (by linarith)
  linarith
lemma D_facts (V L : ℝ) (b Q0 D : ℕ) (hb : 1 ≤ b) (hbL : (b : ℝ) ≤ L) (hV8 : 8 * (1 + L) ≤ V)
    (hQ0 : V - 1 < Q0) (hD : (Q0 : ℝ) < D * b + b) : V / (2 * b) ≤ D ∧ 1 ≤ D := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : V / (2 * b) ≤ D := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨h1, ?_⟩
  have : (4 : ℝ) ≤ V / (2 * b) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have : (1 : ℝ) ≤ D := by linarith
  exact_mod_cast this
set_option maxHeartbeats 10000000 in

theorem goldfeld_ev : ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X →
    (X : ℝ) / (4 * Real.log (b * X : ℕ)) ≤ (Gset b X).card := by
  classical
  obtain ⟨c, hc, K1, hK1⟩ := LeanLab.PNTPort.PsiChi.siegelWalfisz 1 one_pos
  obtain ⟨B, hB, K2, hK2⟩ := LeanLab.PNTPort.BVMax.bvPi 3 (by norm_num)
  set C1 : ℝ := Real.log 4 + 4 + 8 * T32 with hC1
  have hT32 : 0 ≤ T32 := tsum_nonneg (fun n ↦ by positivity)
  have hC10 : 0 ≤ C1 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  set nB : ℕ := ⌈B⌉₊ + 1 with hnB
  set Cbig : ℝ := 720 * Real.exp 1 * (B + 10) with hCbig

  have hy := ((ev_log_exp_small' (160 * K1) hc).and
    ((ev_polylog 2 (s := 1 / 2) (δ := 1 / 80) (by norm_num) (by norm_num)).and
    ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop (40 * |K2| + 1))).and
    ((ev_polylog nB (s := 1 / 2) (δ := 1 / 8) (by norm_num) (by norm_num)).and
    (eventually_ge_atTop (3 : ℝ))))))
  obtain ⟨a1, ha1⟩ := eventually_atTop.mp hy
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (ev_li_main C1 hC10 (δ := 1 / 40) (by norm_num) (by norm_num))

  have ht := ((ev_loglog Cbig (δ := 1 / 16) (by norm_num)).and
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually (eventually_ge_atTop (3 : ℝ))).and
    ((ev_polylog 4 (s := 1 / 4) (δ := 1 / (10 ^ 6 * Real.exp 1)) (by norm_num) (by positivity)).and
    ((ev_polylog 1 (s := 1 / 8) (δ := 1 / (320 * T32 + 1)) (by norm_num) (by positivity)).and
    ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 * Real.log 2))).and
    (eventually_ge_atTop (16 : ℝ)))))))
  obtain ⟨a2, ha2⟩ := eventually_atTop.mp ht
  refine ⟨⌈max a1 a2⌉₊ + N1 + 16, fun X hX b hb hbX ↦ ?_⟩

  have hX16 : 16 ≤ X := by omega
  have hXa1 : a1 ≤ (X : ℝ) := by
    have := Nat.le_ceil (max a1 a2)
    have : (⌈max a1 a2⌉₊ : ℝ) ≤ X := by exact_mod_cast (by omega : ⌈max a1 a2⌉₊ ≤ X)
    linarith [le_max_left a1 a2, Nat.le_ceil (max a1 a2)]
  have hXa2 : a2 ≤ (X : ℝ) := by
    have : (⌈max a1 a2⌉₊ : ℝ) ≤ X := by exact_mod_cast (by omega : ⌈max a1 a2⌉₊ ≤ X)
    linarith [le_max_right a1 a2, Nat.le_ceil (max a1 a2)]
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ := ha2 (X : ℝ) hXa2
  set x : ℕ := b * X with hxdef
  have hxX : X ≤ x := Nat.le_mul_of_pos_left X hb
  have hxR : (X : ℝ) ≤ x := by exact_mod_cast hxX
  obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := ha1 (x : ℝ) (hXa1.trans hxR)
  have hli := hN1 x (by omega)
  set lX := Real.log X with hlX
  set L := Real.log x with hL
  have hX0 : (0 : ℝ) < X := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX11 : 11 ≤ lX := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hxle : (x : ℝ) ≤ X * lX := by rw [hxdef]; push_cast; nlinarith
  have hLge : lX ≤ L := Real.log_le_log hX0 hxR
  have hlXX : lX ≤ X := (Real.log_le_sub_one_of_pos hX0).trans (by linarith)
  have hLle : L ≤ 2 * lX := by
    have : (x : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
    have h := Real.log_le_log (by positivity) this
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hL0 : 0 < L := by linarith
  have hφb : (0 : ℝ) < (b.totient : ℕ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφble : ((b.totient : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.totient_le b
  set M : ℝ := (x : ℝ) / ((b.totient : ℕ) : ℝ) with hM
  have hMX : (X : ℝ) ≤ M := by
    rw [hM, le_div_iff₀ hφb, hxdef]; push_cast; nlinarith
  have hbφ : (b : ℝ) / ((b.totient : ℕ) : ℝ) * X = M := by rw [hM, hxdef]; push_cast; field_simp

  set r : ℝ := (X : ℝ) ^ (1 / 8 : ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hrpow : ∀ k : ℕ, r ^ k = (X : ℝ) ^ ((k : ℝ) / 8) := by
    intro k; rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; ring_nf
  have hr8 : r ^ 8 = X := by rw [hrpow]; norm_num
  have hr2 : (X : ℝ) ^ (1 / 4 : ℝ) = r ^ 2 := by rw [hrpow]; norm_num
  have hr4 : Real.sqrt X = r ^ 4 := by rw [Real.sqrt_eq_rpow, hrpow]; norm_num
  have ht3' : (1 + lX) ^ 4 ≤ r ^ 2 / (10 ^ 6 * Real.exp 1) := by
    rw [← hr2]; linarith [ht3, show 1 / (10 ^ 6 * Real.exp 1) * (X : ℝ) ^ (1 / 4 : ℝ) =
      (X : ℝ) ^ (1 / 4 : ℝ) / (10 ^ 6 * Real.exp 1) by ring]
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hlX1 : (1 : ℝ) ≤ 1 + lX := by linarith

  obtain ⟨W, hWdef⟩ : ∃ W : ℕ, W = ⌊r⌋₊ := ⟨_, rfl⟩
  have hWr : (W : ℝ) ≤ r := hWdef ▸ Nat.floor_le hr0.le
  have hWr' : r - 1 < W := hWdef ▸ Nat.sub_one_lt_floor r
  have hW2 : 2 ≤ W := by
    have : (2 : ℝ) < W := by linarith
    exact_mod_cast this.le
  have hW0 : (0 : ℝ) < W := by positivity
  have hlogr : Real.log r = lX / 8 := by rw [hr, Real.log_rpow hX0]; ring
  have hlogW : lX / 16 ≤ Real.log W := by
    have h := Real.log_le_log (by positivity) (show r / 2 ≤ W by linarith)
    rw [Real.log_div hr0.ne' (by norm_num), hlogr] at h
    linarith
  have hlogW' : Real.log W ≤ lX / 8 := by rw [← hlogr]; exact Real.log_le_log hW0 hWr
  set R : ℝ := (W : ℝ) ^ 2 * (1 + Real.log ((W : ℝ) ^ 2)) ^ 3 + (W + 1) with hRdef
  have hR : R ≤ 3 * r ^ 2 * (1 + lX) ^ 3 := by
    have h1 : (W : ℝ) ^ 2 ≤ r ^ 2 := by gcongr
    have hW1 : (1 : ℝ) ≤ W := by linarith
    have h2 : 0 ≤ Real.log ((W : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ hW1)
    have h3 : Real.log ((W : ℝ) ^ 2) ≤ lX := by rw [Real.log_pow]; push_cast; linarith
    have h4 : (1 + Real.log ((W : ℝ) ^ 2)) ^ 3 ≤ (1 + lX) ^ 3 := by gcongr
    have h5 : (W : ℝ) + 1 ≤ r ^ 2 := by nlinarith
    have h6 : (1 : ℝ) ≤ (1 + lX) ^ 3 := one_le_pow₀ hlX1
    calc R ≤ r ^ 2 * (1 + lX) ^ 3 + r ^ 2 := by
          rw [hRdef]; gcongr
      _ ≤ 3 * r ^ 2 * (1 + lX) ^ 3 := by nlinarith

  set S : ℕ := Nat.sqrt x with hSdef
  have hSx : (S : ℝ) ≤ Real.sqrt x := Real.nat_sqrt_le_real_sqrt
  have hS1 : x < (S + 1) ^ 2 := by rw [pow_two]; exact Nat.lt_succ_sqrt x
  have hSX : S ≤ X := by
    have hbX : b ≤ X := by
      have : (b : ℝ) ≤ X := hbX.trans hlXX
      exact_mod_cast this
    calc S ≤ Nat.sqrt (X * X) := Nat.sqrt_le_sqrt (Nat.mul_le_mul_right X hbX)
      _ = X := Nat.sqrt_eq X
  have hSlow : r ^ 4 / 2 ≤ S := by
    have h1 : Real.sqrt X ≤ Nat.sqrt X + 1 := Real.real_sqrt_le_nat_sqrt_succ
    have h2 : Nat.sqrt X ≤ S := Nat.sqrt_le_sqrt hxX
    have h3 : (81 : ℝ) ≤ r ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) ht2 4; norm_num at this; linarith
    have : ((Nat.sqrt X : ℕ) : ℝ) ≤ S := by exact_mod_cast h2
    rw [hr4] at h1
    linarith

  set V : ℝ := Real.sqrt x / L ^ B with hV
  have hLB : L ^ B * (1 + L) * 8 ≤ Real.sqrt x := by
    rw [← Real.sqrt_eq_rpow] at hy4
    exact LB_fact L B _ nB hL0 hB (by rw [hnB]; push_cast; linarith [Nat.le_ceil B]) hy4
  have hLB0 : 0 < L ^ B := Real.rpow_pos_of_pos hL0 B
  have hV8 : 8 * (1 + L) ≤ V := by
    rw [hV, le_div_iff₀ hLB0]; linarith
  set Q0 : ℕ := ⌊V⌋₊ with hQ0
  set D : ℕ := Q0 / b with hDdef
  have hQ0V : V - 1 < Q0 := Nat.sub_one_lt_floor V
  have hDlt : (Q0 : ℝ) < D * b + b := by exact_mod_cast Nat.lt_div_mul_add (a := Q0) (by omega)
  have hbL : (b : ℝ) ≤ L := hbX.trans hLge
  obtain ⟨hDlow, hD1⟩ := D_facts V L b Q0 D hb hbL hV8 hQ0V hDlt
  have hbD : b * D ≤ Q0 := by rw [mul_comm]; exact Nat.div_mul_le_self Q0 b
  have hDS : D ≤ S := by
    have h1 : D ≤ Q0 := Nat.div_le_self Q0 b
    have h2 : Q0 ≤ S := by
      rw [hQ0, hSdef, ← Real.nat_floor_real_sqrt_eq_nat_sqrt]
      apply Nat.floor_mono
      rw [hV, div_le_iff₀ hLB0]
      have : (1 : ℝ) ≤ L ^ B := Real.one_le_rpow (by linarith) hB.le
      nlinarith [Real.sqrt_nonneg (x : ℝ)]
    omega
  have hcore := goldfeld_core b X D S W Q0 hb hD1 hDS hSX hbD hS1 hW2
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hxleL : (x : ℝ) ≤ X * L := hxle.trans (by gcongr)
  have hA1 : 0 ≤ Real.log (1 + lX) := Real.log_nonneg (by linarith)

  have hsw := hK1 (x : ℝ) hx2 b 1 hb (Nat.coprime_one_left b) (by rw [Real.rpow_one]; exact hbL)
  have hpt := (psi_sub_thetaAP (x := (x : ℝ)) (y := (x : ℝ)) b 1 hx0.le le_rfl (by linarith)).2
  have hθeq : thetaAP (x : ℝ) b 1 = thetaN x b 1 := by unfold thetaAP; rw [Nat.floor_natCast]
  have hE1 := E1_le K1 L (Real.exp (-c * Real.sqrt L)) x X (Real.exp_pos _).le hx0.le hL0.le hX0.le hy1 hxleL
  rw [← Real.sqrt_eq_rpow] at hy2
  have hE2 := E2_le L x X hL0 hx0 hX0.le hxleL hy2
  have hθ : M - X / 40 - X / 40 ≤ thetaN x b 1 := by
    rw [← hθeq]
    have := (abs_le.mp hsw).1
    simp only [hM] at *
    linarith

  have hQsub : (Qset b X).card ≤ ((range X).filter (fun k ↦ (b * k + 1).Prime)).card := by
    apply card_le_card; intro n hn; simp only [Qset, mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩
  have hbt := Erdos456BT.bt_lite b X W (6 * b) (dvd_mul_right 6 b) (by positivity) (dvd_mul_left b 6) hb hW2
  have hF6 : Erdos456TwoForm.F (6 * b) ≤ 6 * Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ)) := by
    have h1 : Erdos456TwoForm.F (6 * b) ≤ Erdos456Avg.U (6 * b) := Erdos456Avg.F_le_U (by positivity)
    have h2 : Erdos456Avg.U (6 * b) ≤ Erdos456Avg.U 6 * Erdos456Avg.U b :=
      Erdos456Avg.U_mul_le (by norm_num) (by omega)
    have h6 : Erdos456Avg.U 6 ≤ 6 := by
      have h23 : Erdos456Avg.U (2 * 3) ≤ Erdos456Avg.U 2 * Erdos456Avg.U 3 :=
        Erdos456Avg.U_mul_le (by norm_num) (by norm_num)
      have hU2 : Erdos456Avg.U 2 = Erdos456Avg.u 2 := by
        unfold Erdos456Avg.U; rw [Nat.prime_two.primeFactors, prod_singleton]
      have hU3 : Erdos456Avg.U 3 = Erdos456Avg.u 3 := by
        unfold Erdos456Avg.U; rw [Nat.prime_three.primeFactors, prod_singleton]
      rw [hU2, hU3] at h23
      have : Erdos456Avg.u 2 * Erdos456Avg.u 3 = 21 / 4 := by unfold Erdos456Avg.u; norm_num
      norm_num at h23; linarith
    have hbe := U_le_e b hb
    have hUb := Erdos456Avg.U_nonneg b
    calc Erdos456TwoForm.F (6 * b) ≤ Erdos456Avg.U 6 * Erdos456Avg.U b := h1.trans h2
      _ ≤ 6 * (Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ))) := by gcongr
      _ = _ := by ring
  have hlogW0 : 0 < Real.log W := by linarith
  have hQc : ((Qset b X).card : ℝ) ≤ 6 * Real.exp 1 * M / Real.log W + R := by
    have h1 : ((Qset b X).card : ℝ) ≤ ((range X).filter (fun k ↦ (b * k + 1).Prime)).card := by
      exact_mod_cast hQsub
    have h2 : Erdos456TwoForm.F (6 * b) * X / Real.log W ≤ 6 * Real.exp 1 * M / Real.log W := by
      apply div_le_div_of_nonneg_right _ hlogW0.le
      rw [← hbφ]
      calc Erdos456TwoForm.F (6 * b) * X ≤ 6 * Real.exp 1 * ((b : ℝ) / ((b.totient : ℕ) : ℝ)) * X := by gcongr
        _ = _ := by ring
    rw [hRdef]; linarith
  have hlbA : Real.log (2 * b) ≤ 1 + Real.log (1 + lX) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have h1 : Real.log b ≤ Real.log (1 + lX) := Real.log_le_log (by positivity) (by linarith)
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlb2 : Real.log (2 * b) ≤ 1 + lX := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + lX by linarith)
    linarith
  have hlb0 : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have hCbig240 : 240 * Real.exp 1 ≤ Cbig := by
    rw [hCbig]
    have h1 : (240 : ℝ) ≤ 720 * (B + 10) := by linarith only [hB]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
    linarith only [this]
  have hAt : Cbig * (1 + Real.log (1 + lX)) ≤ lX / 16 := by linarith [ht1]
  have hlogQ : 240 * Real.exp 1 * (1 + Real.log (1 + lX)) ≤ Real.log W := by
    have : 240 * Real.exp 1 * (1 + Real.log (1 + lX)) ≤ Cbig * (1 + Real.log (1 + lX)) := by
      gcongr
    linarith
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    have : 0 ≤ Real.log ((W : ℝ) ^ 2) := Real.log_nonneg (one_le_pow₀ (by linarith))
    positivity
  have hQ := Q_helper _ M X (Real.log W) (Real.log (2 * b)) R r lX (by positivity) (by positivity)
    hlogW0 hQc hlb0 hlbA hlb2 hlogQ hR0 hR (by linarith) ht3' hr8 ht2

  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hlogD : Real.log D ≤ L / 2 := by
    have h1 : (D : ℝ) ≤ Real.sqrt x := by
      have : (D : ℝ) ≤ S := by exact_mod_cast hDS
      linarith
    have := Real.log_le_log hD0 h1
    rw [Real.log_sqrt hx0.le] at this; linarith
  have hmain := main_helper (liN x) ((b.totient : ℕ) : ℝ) (Real.log D) L C1 x (liN_nonneg x) hφb hlogD hli

  have hbv0 := hK2 (x : ℝ) hx2 (fun _ ↦ 1) (fun q ↦ Nat.coprime_one_left q) (fun _ ↦ (x : ℝ))
    (fun _ ↦ ⟨hx0.le, le_rfl⟩)
  have hbvs : ∑ q ∈ Icc 1 Q0, |piN x q 1 - liN x / ((q.totient : ℕ) : ℝ)| ≤ K2 * x / L ^ 3 := by
    have e : ∀ q, piAP (x : ℝ) q 1 = piN x q 1 := fun q ↦ by unfold piAP; rw [Nat.floor_natCast]
    have e2 : liD (x : ℝ) = liN x := by unfold liD; rw [Nat.floor_natCast]
    simp only [e, e2] at hbv0
    have h3 : L ^ (3 : ℝ) = L ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast L 3
    rw [← h3]
    exact hbv0
  have hQ01 : 1 ≤ Q0 := le_trans hD1 (Nat.div_le_self Q0 b)
  have hlQ : Real.log Q0 ≤ L := by
    apply Real.log_le_log (by exact_mod_cast hQ01)
    have : Q0 ≤ x := by
      have : D ≤ Q0 := Nat.div_le_self Q0 b
      have h2 : Q0 ≤ S := by
        rw [hQ0, hSdef, ← Real.nat_floor_real_sqrt_eq_nat_sqrt]
        apply Nat.floor_mono
        rw [hV, div_le_iff₀ hLB0]
        have : (1 : ℝ) ≤ L ^ B := Real.one_le_rpow (by linarith) hB.le
        nlinarith [Real.sqrt_nonneg (x : ℝ)]
      exact h2.trans (Nat.sqrt_le_self x)
    exact_mod_cast this
  have hbv := bv_helper (Real.log Q0) _ K2 x X L (Real.log_natCast_nonneg Q0) hlQ
    (sum_nonneg (fun _ _ ↦ abs_nonneg _)) hbvs hx0.le hxleL hX0.le hy3

  have hS0 : (0 : ℝ) < S := by have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
                               have : (D : ℝ) ≤ S := by exact_mod_cast hDS
                               linarith
  have hlogS : Real.log S ≤ L / 2 := by
    have := Real.log_le_log hS0 hSx; rw [Real.log_sqrt hx0.le] at this; linarith
  have hlogV : Real.log V = L / 2 - B * Real.log L := by
    rw [hV, Real.log_div (Real.sqrt_pos.mpr hx0).ne' hLB0.ne', Real.log_sqrt hx0.le, Real.log_rpow hL0]
  have hlogDlow : L / 2 - B * Real.log L - Real.log (2 * b) ≤ Real.log D := by
    have hV0 : 0 < V := by linarith
    have := Real.log_le_log (by positivity) hDlow
    rw [Real.log_div hV0.ne' (by positivity), hlogV] at this
    linarith
  have hlogL : Real.log L ≤ 1 + Real.log (1 + lX) := by
    have h1 : Real.log L ≤ Real.log (2 * lX) := Real.log_le_log hL0 hLle
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h2 : Real.log lX ≤ Real.log (1 + lX) := Real.log_le_log (by linarith) (by linarith)
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hl4 : Real.log 4 ≤ 2 := by
    have h := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num at h ⊢; linarith
  have hT1 : Real.log S - Real.log D + Real.log 4 + 5 ≤ (B + 10) * (1 + Real.log (1 + lX)) := by
    have : B * Real.log L ≤ B * (1 + Real.log (1 + lX)) := by gcongr
    nlinarith
  have hbφle : (b : ℝ) / ((b.totient : ℕ) : ℝ) ≤ lX := by
    have hφ1 : (1 : ℝ) ≤ ((b.totient : ℕ) : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    calc (b : ℝ) / ((b.totient : ℕ) : ℝ) ≤ b / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hφ1
      _ = b := div_one _
      _ ≤ lX := hbX
  have hlWA : 720 * Real.exp 1 * (B + 10) * (1 + Real.log (1 + lX)) ≤ Real.log W := by
    rw [hCbig] at hAt; linarith
  have hSr : (S : ℝ) ≤ r ^ 4 * (1 + lX) := by
    have h1 : Real.sqrt x ≤ Real.sqrt (X * lX) := Real.sqrt_le_sqrt hxle
    rw [Real.sqrt_mul hX0.le, hr4] at h1
    have h2 : Real.sqrt lX ≤ 1 + lX := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have : r ^ 4 * Real.sqrt lX ≤ r ^ 4 * (1 + lX) := by gcongr
    linarith
  have hgap := gap_helper ((b : ℝ) / ((b.totient : ℕ) : ℝ)) M X (Real.log W)
    (Real.log S - Real.log D + Real.log 4 + 5) S R r lX (1 + Real.log (1 + lX)) B
    (by positivity) hbφ hbφle (by linarith) hlogW0 (by positivity) hX0.le hT1 (by linarith) hB hlWA
    hS0.le hSr hR0 hR (by linarith) ht3' hr8 ht2

  have he7 := e7_helper X lX T32 S r hX0.le (by linarith) hT32 ht2 hSlow (by simpa using ht4)

  have hfin := final_alg M X _ _ _ _ _ _ _ hθ hQ hmain hbv hgap he7 hMX hcore
  rw [div_le_iff₀ (by positivity)]
  calc (X : ℝ) = 4 * (X / 4) := by ring
    _ ≤ 4 * (L * (Gset b X).card) := by linarith only [hfin]
    _ = ((Gset b X).card : ℝ) * (4 * L) := by ring
end Erdos456Goldfeld
end

end
