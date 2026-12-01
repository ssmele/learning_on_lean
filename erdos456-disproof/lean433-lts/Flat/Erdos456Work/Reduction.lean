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

section

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta
namespace Erdos456Final
open Erdos456 Filter Nat Topology
open scoped Classical in

def Statement_i : Prop :=
  Tendsto (fun N ↦ (count (fun n ↦ m n < p n) N : ℝ) / (N : ℝ)) atTop (𝓝 1)
open scoped Classical in
theorem disproof_of_density (S : ℕ → Prop) (hS : ∀ n, S n → m n = p n)
    (h : ∃ c : ℝ, 0 < c ∧ ∃ᶠ N : ℕ in atTop, c * N ≤ (count S N : ℝ)) : ¬ Statement_i := by
  intro hT
  obtain ⟨c, hc, hfreq⟩ := h
  have hev : ∀ᶠ N : ℕ in atTop, 1 - c < (count (fun n ↦ m n < p n) N : ℝ) / N :=
    hT.eventually (lt_mem_nhds (by linarith))
  obtain ⟨N, hN1, hN2⟩ := (hfreq.and_eventually (hev.and (eventually_gt_atTop 0))).exists
  obtain ⟨hlt, hNpos⟩ := hN2
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hsum : count (fun n ↦ m n < p n) N + count S N ≤ N := by
    rw [count_eq_card_filter_range, count_eq_card_filter_range]
    calc ((Finset.range N).filter (fun n ↦ m n < p n)).card + ((Finset.range N).filter S).card
        ≤ ((Finset.range N).filter (fun n ↦ m n < p n)).card
          + ((Finset.range N).filter (fun n ↦ ¬ m n < p n)).card := by
          apply Nat.add_le_add_left
          apply Finset.card_le_card
          intro n hn
          simp only [Finset.mem_filter] at hn ⊢
          exact ⟨hn.1, by rw [hS n hn.2]; exact lt_irrefl _⟩
      _ = N := by rw [Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hsumR : (count (fun n ↦ m n < p n) N : ℝ) + count S N ≤ N := by exact_mod_cast hsum
  rw [lt_div_iff₀ hNR] at hlt
  linarith
theorem mn_le_pn (n : ℕ) : m n ≤ p n := by
  unfold m p
  rcases eq_or_ne n 0 with hn | hn
  · subst hn
    have hempty : {k | 0 < k ∧ (0 : ℕ) ∣ totient k} = (∅ : Set ℕ) := by
      ext k
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hk
      rw [zero_dvd_iff]
      have := Nat.totient_pos.mpr hk
      omega
    rw [hempty, Nat.sInf_empty]
    exact Nat.zero_le _
  · have hne : {k | k.Prime ∧ k ≡ 1 [MOD n]}.Nonempty := by
      obtain ⟨q, _, hq, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hn (Nat.coprime_one_left n)
      exact ⟨q, hq, hmod⟩
    obtain ⟨hp, hmod⟩ := Nat.sInf_mem hne
    apply Nat.sInf_le
    refine ⟨hp.pos, ?_⟩
    rw [Nat.totient_prime hp]
    exact (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
lemma mod_eq_one' {n k : ℕ} (hn : 2 ≤ n) (h : k ≡ 1 [MOD n]) : k % n = 1 := by
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]
lemma modEq_one_of_eq' {n k j : ℕ} (h : k = j * n + 1) : k ≡ 1 [MOD n] := by
  subst h
  simp [Nat.ModEq, Nat.add_mod]
theorem p_eq_of_first_prime {n j : ℕ} (hn : 2 ≤ n) (hp : (j * n + 1).Prime)
    (hmin : ∀ i, 1 ≤ i → i < j → ¬ (i * n + 1).Prime) : p n = j * n + 1 := by
  have hmem : j * n + 1 ∈ {k : ℕ | k.Prime ∧ k ≡ 1 [MOD n]} := ⟨hp, modEq_one_of_eq' rfl⟩
  unfold p
  apply le_antisymm (Nat.sInf_le hmem)
  apply le_csInf ⟨j * n + 1, hmem⟩
  rintro k ⟨hk, hmod⟩
  by_contra hlt
  have hlt' : k < j * n + 1 := by omega
  have hd := Nat.div_add_mod k n
  rw [mod_eq_one' hn hmod] at hd
  have hq0 : k / n ≠ 0 := by
    intro h0
    rw [h0] at hd
    have := hk.two_le
    omega
  have hqj : k / n < j := by
    by_contra hq
    have := Nat.mul_le_mul_right n (not_lt.mp hq)
    rw [mul_comm n (k / n)] at hd
    omega
  apply hmin (k / n) (Nat.one_le_iff_ne_zero.mpr hq0) hqj
  rw [show k / n * n + 1 = k by rw [mul_comm]; exact hd]
  exact hk
theorem m_eq_p_of_good {n P s b : ℕ} (hn2 : 2 ≤ n) (hn : n = P * s) (hP : P.Prime) (hs : 0 < s)
    (hPbs : b * s < P) (hp : (b * n + 1).Prime)
    (hfirst : ∀ i, 1 ≤ i → i < b → ¬ (i * n + 1).Prime)
    (hnow : ∀ g u : ℕ, g ∣ s → g < s → 1 ≤ u → (g * u * P + 1).Prime → ¬ g * u * m (s / g) < b * s) :
    m n = p n := by
  have hpn := p_eq_of_first_prime hn2 hp hfirst
  by_contra hne
  have hlt : m n < p n := lt_of_le_of_ne (mn_le_pn n) hne
  obtain ⟨g, u, hg, hgs, hu, hpr, hlt'⟩ :=
    Erdos456StepC.witness_divisor hn hP hs hPbs hpn hfirst hlt
  exact hnow g u hg hgs hu hpr hlt'
end Erdos456Final
namespace Erdos456Final
open Finset Erdos456Avg Erdos456Mertens
lemma card_congr_le (S : Finset ℕ) (B q : ℕ) (hq : 1 ≤ q) (hS : S ⊆ Icc 1 B)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a % q = b % q) : S.card ≤ B / q + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with h | hne
  · simp [h]
  set b0 := S.min' hne with hb0
  have hb0S : b0 ∈ S := min'_mem S hne
  calc S.card ≤ (range (B / q + 1)).card := by
        apply card_le_card_of_injOn (fun b ↦ (b - b0) / q)
        · intro b hb
          have hbB := (mem_Icc.mp (hS hb)).2
          have hb01 := (mem_Icc.mp (hS hb0S)).1
          simp only [coe_range, Set.mem_Iio]
          have : (b - b0) / q ≤ B / q := Nat.div_le_div_right (by omega)
          omega
        · intro a ha b hb hab
          simp only at hab
          have hab0 : b0 ≤ a := min'_le S a ha
          have hbb0 : b0 ≤ b := min'_le S b hb
          have h1 : (a - b0) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq (hc a ha b0 hb0S)
          have h2 : (b - b0) % q = 0 := Nat.sub_mod_eq_zero_of_mod_eq (hc b hb b0 hb0S)
          have e1 := Nat.div_add_mod (a - b0) q
          have e2 := Nat.div_add_mod (b - b0) q
          rw [h1, hab] at e1
          rw [h2] at e2
          omega
    _ = B / q + 1 := card_range _
lemma ap_count (d u B e : ℕ) (he : 1 ≤ e) (hcop : Nat.Coprime e d) :
    ((Icc 1 B).filter (fun b ↦ u < b * d ∧ e ∣ b * d - u)).card ≤ B / e + 1 := by
  apply card_congr_le _ B e he (filter_subset _ _)
  intro a ha b hb
  simp only [mem_filter] at ha hb
  have h1 : u ≡ a * d [MOD e] := (Nat.modEq_iff_dvd' ha.2.1.le).mpr ha.2.2
  have h2 : u ≡ b * d [MOD e] := (Nat.modEq_iff_dvd' hb.2.1.le).mpr hb.2.2
  have h3 : a * d ≡ b * d [MOD e] := h1.symm.trans h2
  exact Nat.ModEq.cancel_right_of_coprime hcop h3
lemma u_sub_one_le {p : ℕ} (hp : 2 ≤ p) : u p - 1 ≤ 4 / (p : ℝ) := by
  unfold u
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
  rw [add_sub_cancel_left, div_le_div_iff₀ h1 (by linarith)]
  nlinarith
lemma u_pow_sub_le {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    u p ^ k - 1 ≤ 4 * k * 3 ^ (k - 1) / (p : ℝ) := by
  have h1 := Erdos456Avg.pow_sub_one_le (u p) (one_le_u p) k
  have h3 : u p ≤ 3 := u_le_three hp
  have h2 := u_sub_one_le hp
  have hu1 : 0 ≤ u p - 1 := by linarith [one_le_u p]
  have hpk : u p ^ (k - 1) ≤ 3 ^ (k - 1) := pow_le_pow_left₀ (by linarith [one_le_u p]) h3 _
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  calc u p ^ k - 1 ≤ k * u p ^ (k - 1) * (u p - 1) := h1
    _ ≤ k * 3 ^ (k - 1) * (4 / p) := by gcongr
    _ = 4 * k * 3 ^ (k - 1) / (p : ℝ) := by ring
end Erdos456Final
namespace Erdos456Final
open Finset Erdos456Avg Erdos456Mertens
lemma u_le_exp {p : ℕ} (hp : 2 ≤ p) : u p ≤ Real.exp (4 / p) := by
  have h := u_sub_one_le hp
  linarith [Real.add_one_le_exp (4 / (p : ℝ))]
lemma large_part_le (v k : ℕ) (hv : 1 ≤ v) (y : ℝ) (hy : 3 ≤ y) (hlog : Real.log v ≤ y) :
    ∏ p ∈ v.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)), u p ^ k ≤ Real.exp (4 * k) := by
  classical
  set T := v.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)) with hT
  have hy0 : 0 < y := by linarith
  have hfac : ∀ p ∈ T, u p ^ k ≤ Real.exp (4 * k / y) := by
    intro p hp
    obtain ⟨hpf, hpy⟩ := mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primeFactors hpf).two_le
    calc u p ^ k ≤ Real.exp (4 / p) ^ k := pow_le_pow_left₀ (by linarith [one_le_u p]) (u_le_exp hp2) k
      _ = Real.exp (k * (4 / p)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (4 * k / y) := by
          apply Real.exp_le_exp.mpr
          rw [mul_div_assoc', mul_comm]
          apply div_le_div_of_nonneg_left (by positivity) hy0 hpy.le
  have hc : (T.card : ℝ) ≤ y := by
    have hdvd : ∏ p ∈ T, p ∣ v := by
      apply Finset.prod_primes_dvd
      · intro p hp; exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).prime
      · intro p hp; exact Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
    have hle : (∏ p ∈ T, p : ℕ) ≤ v := Nat.le_of_dvd (by omega) hdvd
    have hpow : y ^ T.card ≤ ((∏ p ∈ T, p : ℕ) : ℝ) := by
      push_cast
      calc y ^ T.card = ∏ _p ∈ T, y := by rw [prod_const]
        _ ≤ ∏ p ∈ T, (p : ℝ) := prod_le_prod (fun _ _ ↦ hy0.le) (fun p hp ↦ (mem_filter.mp hp).2.le)
    have h1 : (T.card : ℝ) * Real.log y ≤ Real.log v := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (hpow.trans (by exact_mod_cast hle))
    have hly : 1 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy0]
      have := Real.exp_one_lt_d9; norm_num at this; linarith
    nlinarith
  calc ∏ p ∈ T, u p ^ k ≤ ∏ _p ∈ T, Real.exp (4 * k / y) :=
        prod_le_prod (fun p _ ↦ by have := one_le_u p; positivity) hfac
    _ = Real.exp (T.card * (4 * k / y)) := by rw [prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp (4 * k) := by
        apply Real.exp_le_exp.mpr
        have : (T.card : ℝ) * (4 * k / y) = 4 * k * (T.card / y) := by ring
        rw [this]
        have : (T.card : ℝ) / y ≤ 1 := by rw [div_le_one hy0]; exact hc
        have hk : (0 : ℝ) ≤ 4 * k := by positivity
        nlinarith
end Erdos456Final
namespace Erdos456Final
open Finset Erdos456Avg Erdos456Mertens
noncomputable def hk (k p : ℕ) : ℝ := u p ^ k - 1
lemma hk_nonneg (k p : ℕ) : 0 ≤ hk k p := by
  unfold hk; have := one_le_pow₀ (n := k) (one_le_u p); linarith
lemma U_pow_le_smooth (v k Y : ℕ) (hv : 1 ≤ v) (y : ℝ) (hy : 3 ≤ y) (hlog : Real.log v ≤ y)
    (hY : Y = ⌊y⌋₊) :
    U v ^ k ≤ Real.exp (4 * k) *
      ∏ p ∈ Nat.primesLE Y, (1 + if p ∣ v then hk k p else 0) := by
  classical
  have hsplit : U v ^ k = (∏ p ∈ v.primeFactors.filter (fun p : ℕ ↦ y < (p : ℝ)), u p ^ k) *
      ∏ p ∈ v.primeFactors.filter (fun p : ℕ ↦ ¬ y < (p : ℝ)), u p ^ k := by
    rw [U, ← prod_pow, prod_filter_mul_prod_filter_not]
  rw [hsplit]
  have hsmall : ∏ p ∈ v.primeFactors.filter (fun p : ℕ ↦ ¬ y < (p : ℝ)), u p ^ k =
      ∏ p ∈ Nat.primesLE Y, (1 + if p ∣ v then hk k p else 0) := by
    have hset : v.primeFactors.filter (fun p : ℕ ↦ ¬ y < (p : ℝ)) = (Nat.primesLE Y).filter (· ∣ v) := by
      ext p
      simp only [mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, not_lt]
      constructor
      · rintro ⟨⟨hp, hpv, _⟩, hpy⟩
        exact ⟨⟨by rw [hY]; exact Nat.le_floor hpy, hp⟩, hpv⟩
      · rintro ⟨⟨hpY, hp⟩, hpv⟩
        refine ⟨⟨hp, hpv, by omega⟩, ?_⟩
        rw [hY] at hpY
        exact (Nat.le_floor_iff (by linarith)).mp hpY
    rw [hset, prod_filter]
    apply prod_congr rfl
    intro p _
    split_ifs <;> simp [hk]
  rw [hsmall]
  apply mul_le_mul_of_nonneg_right (large_part_le v k hv y hy hlog)
  exact prod_nonneg (fun p _ ↦ by have := hk_nonneg k p; split_ifs <;> linarith)
theorem ap_mean (k d t B : ℕ) (hd : 1 ≤ d) (y : ℝ) (hy : 3 ≤ y)
    (hlog : Real.log ((B * d : ℕ) : ℝ) ≤ y) :
    ∑ b ∈ (Icc 1 B).filter (fun b ↦ t < b * d), U (b * d - t) ^ k ≤
      Real.exp (4 * k) * (B * (U d ^ k * Real.exp (4 * k * 3 ^ (k - 1))) +
        Real.exp (4 * k * 3 ^ (k - 1) * S ⌊y⌋₊)) := by
  classical
  set Y := ⌊y⌋₊ with hY
  set A := (Icc 1 B).filter (fun b ↦ t < b * d) with hA
  set Ck : ℝ := 4 * k * 3 ^ (k - 1) with hCk
  set w : ℕ → ℝ := fun p ↦ if p ∣ d then 1 else 1 / p with hw
  set eT : Finset ℕ → ℕ := fun T ↦ ∏ p ∈ T.filter (fun p ↦ ¬ p ∣ d), p with heT

  have hpt : ∀ b ∈ A, U (b * d - t) ^ k ≤ Real.exp (4 * k) *
      ∑ T ∈ (Nat.primesLE Y).powerset, (∏ p ∈ T, hk k p) * (if eT T ∣ b * d - t then 1 else 0) := by
    intro b hb
    obtain ⟨hbI, htb⟩ := mem_filter.mp hb
    have hv1 : 1 ≤ b * d - t := by omega
    have hvle : b * d - t ≤ B * d := by
      have := Nat.mul_le_mul_right d (mem_Icc.mp hbI).2; omega
    have hlogv : Real.log ((b * d - t : ℕ) : ℝ) ≤ y :=
      (Real.log_le_log (by exact_mod_cast hv1) (by exact_mod_cast hvle)).trans hlog
    refine (U_pow_le_smooth _ k Y hv1 y hy hlogv hY).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [prod_one_add]
    apply sum_le_sum
    intro T hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp (mem_powerset.mp hT hp)).2
    by_cases hall : ∀ p ∈ T, p ∣ b * d - t
    · have hdvd : eT T ∣ b * d - t := by
        apply Finset.prod_primes_dvd
        · intro p hp; exact (hTp p (mem_filter.mp hp).1).prime
        · intro p hp; exact hall p (mem_filter.mp hp).1
      rw [if_pos hdvd, mul_one]
      apply le_of_eq
      apply prod_congr rfl
      intro p hp; rw [if_pos (hall p hp)]
    · push_neg at hall
      obtain ⟨p, hp, hpn⟩ := hall
      have h0 : ∏ q ∈ T, (if q ∣ b * d - t then hk k q else 0) = 0 :=
        prod_eq_zero hp (by rw [if_neg hpn])
      rw [h0]
      have := prod_nonneg (fun q (_ : q ∈ T) ↦ hk_nonneg k q)
      split_ifs <;> nlinarith

  have hswap : ∑ b ∈ A, ∑ T ∈ (Nat.primesLE Y).powerset,
      (∏ p ∈ T, hk k p) * (if eT T ∣ b * d - t then 1 else 0) =
      ∑ T ∈ (Nat.primesLE Y).powerset, (∏ p ∈ T, hk k p) * (A.filter (fun b ↦ eT T ∣ b * d - t)).card := by
    rw [sum_comm]
    apply sum_congr rfl
    intro T _
    rw [← mul_sum, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
  have hcount : ∀ T ∈ (Nat.primesLE Y).powerset,
      ((A.filter (fun b ↦ eT T ∣ b * d - t)).card : ℝ) ≤ B * ∏ p ∈ T, w p + 1 := by
    intro T hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ (Nat.mem_primesLE.mp (mem_powerset.mp hT hp)).2
    have he1 : 1 ≤ eT T := by
      apply Nat.one_le_iff_ne_zero.mpr
      exact prod_ne_zero_iff.mpr (fun p hp ↦ (hTp p (mem_filter.mp hp).1).ne_zero)
    have hcop : Nat.Coprime (eT T) d := by
      apply Nat.Coprime.prod_left
      intro p hp
      obtain ⟨hpT, hpd⟩ := mem_filter.mp hp
      exact (Nat.Prime.coprime_iff_not_dvd (hTp p hpT)).mpr hpd
    have hc := ap_count d t B (eT T) he1 hcop
    have hsub : A.filter (fun b ↦ eT T ∣ b * d - t) =
        (Icc 1 B).filter (fun b ↦ t < b * d ∧ eT T ∣ b * d - t) := by
      rw [hA, filter_filter]
    rw [hsub]
    have hw' : ∏ p ∈ T, w p = 1 / (eT T : ℝ) := by
      simp only [hw, heT]
      rw [prod_ite, prod_const_one, one_mul]
      push_cast
      rw [prod_div_distrib, prod_const_one]
    rw [hw']
    have he0 : (0 : ℝ) < eT T := by exact_mod_cast he1
    have : ((B / eT T : ℕ) : ℝ) ≤ B * (1 / (eT T : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ he0]; exact_mod_cast Nat.div_mul_le_self B (eT T)
    calc (((Icc 1 B).filter (fun b ↦ t < b * d ∧ eT T ∣ b * d - t)).card : ℝ)
        ≤ ((B / eT T + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ B * (1 / (eT T : ℝ)) + 1 := by push_cast; linarith

  calc ∑ b ∈ A, U (b * d - t) ^ k
      ≤ ∑ b ∈ A, Real.exp (4 * k) * ∑ T ∈ (Nat.primesLE Y).powerset,
          (∏ p ∈ T, hk k p) * (if eT T ∣ b * d - t then 1 else 0) := sum_le_sum hpt
    _ = Real.exp (4 * k) * ∑ T ∈ (Nat.primesLE Y).powerset,
          (∏ p ∈ T, hk k p) * (A.filter (fun b ↦ eT T ∣ b * d - t)).card := by
        rw [← mul_sum, hswap]
    _ ≤ Real.exp (4 * k) * ∑ T ∈ (Nat.primesLE Y).powerset,
          (∏ p ∈ T, hk k p) * (B * ∏ p ∈ T, w p + 1) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply sum_le_sum
        intro T hT
        exact mul_le_mul_of_nonneg_left (hcount T hT) (prod_nonneg (fun p _ ↦ hk_nonneg k p))
    _ = Real.exp (4 * k) * (B * ∏ p ∈ Nat.primesLE Y, (1 + hk k p * w p) +
          ∏ p ∈ Nat.primesLE Y, (1 + hk k p)) := by
        congr 1
        rw [prod_one_add, prod_one_add, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro T _
        rw [prod_mul_distrib]; ring
    _ ≤ Real.exp (4 * k) * (B * (U d ^ k * Real.exp Ck) + Real.exp (Ck * S Y)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hhk : ∀ p ∈ Nat.primesLE Y, hk k p ≤ Ck / p := by
          intro p hp
          have := u_pow_sub_le (Nat.mem_primesLE.mp hp).2.two_le k
          simp only [hk, hCk]; exact this
        apply _root_.add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)

          rw [← prod_filter_mul_prod_filter_not (Nat.primesLE Y) (fun p ↦ p ∣ d)]
          apply mul_le_mul
          · calc ∏ p ∈ (Nat.primesLE Y).filter (fun p ↦ p ∣ d), (1 + hk k p * w p)
                = ∏ p ∈ (Nat.primesLE Y).filter (fun p ↦ p ∣ d), u p ^ k := by
                  apply prod_congr rfl
                  intro p hp
                  simp only [hw, if_pos (mem_filter.mp hp).2, mul_one, hk]; ring
              _ ≤ ∏ p ∈ d.primeFactors, u p ^ k := by
                  have hsub : (Nat.primesLE Y).filter (fun p ↦ p ∣ d) ⊆ d.primeFactors := by
                    intro p hp
                    obtain ⟨hpY, hpd⟩ := mem_filter.mp hp
                    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hpY).2, hpd, by omega⟩
                  rw [← prod_sdiff hsub]
                  have h1 : (1 : ℝ) ≤ ∏ p ∈ d.primeFactors \ (Nat.primesLE Y).filter (fun p ↦ p ∣ d), u p ^ k := by
                    calc (1 : ℝ) = ∏ _p ∈ d.primeFactors \ (Nat.primesLE Y).filter (fun p ↦ p ∣ d), (1 : ℝ) := by simp
                      _ ≤ _ := prod_le_prod (fun _ _ ↦ zero_le_one) (fun p _ ↦ one_le_pow₀ (one_le_u p))
                  have h2 : 0 ≤ ∏ p ∈ (Nat.primesLE Y).filter (fun p ↦ p ∣ d), u p ^ k :=
                    prod_nonneg (fun p _ ↦ by have := one_le_u p; positivity)
                  nlinarith
              _ = U d ^ k := by rw [U, prod_pow]
          · calc ∏ p ∈ (Nat.primesLE Y).filter (fun p ↦ ¬ p ∣ d), (1 + hk k p * w p)
                ≤ ∏ p ∈ (Nat.primesLE Y).filter (fun p ↦ ¬ p ∣ d), Real.exp (Ck * (1 / (p : ℝ) ^ 2)) := by
                  apply prod_le_prod
                  · intro p _
                    have := hk_nonneg k p
                    have : 0 ≤ w p := by simp only [hw]; split_ifs <;> positivity
                    positivity
                  · intro p hp
                    obtain ⟨hpY, hpd⟩ := mem_filter.mp hp
                    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hpY).2.pos
                    have h1 := hhk p hpY
                    simp only [hw, if_neg hpd]
                    have : hk k p * (1 / p) ≤ Ck * (1 / (p : ℝ) ^ 2) := by
                      calc hk k p * (1 / p) ≤ Ck / p * (1 / p) := by gcongr
                        _ = Ck * (1 / (p : ℝ) ^ 2) := by ring
                    linarith [Real.add_one_le_exp (Ck * (1 / (p : ℝ) ^ 2))]
              _ = Real.exp (Ck * ∑ p ∈ (Nat.primesLE Y).filter (fun p ↦ ¬ p ∣ d), 1 / (p : ℝ) ^ 2) := by
                  rw [← Real.exp_sum, mul_sum]
              _ ≤ Real.exp Ck := by
                  apply Real.exp_le_exp.mpr
                  have h1 : ∑ p ∈ (Nat.primesLE Y).filter (fun p ↦ ¬ p ∣ d), 1 / (p : ℝ) ^ 2 ≤ 1 :=
                    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans
                      (sum_primes_inv_sq_le Y)
                  have : 0 ≤ Ck := by rw [hCk]; positivity
                  nlinarith
          · exact prod_nonneg (fun p _ ↦ by
              have := hk_nonneg k p
              have : 0 ≤ w p := by simp only [hw]; split_ifs <;> positivity
              positivity)
          · exact pow_nonneg (U_nonneg d) k
        · calc ∏ p ∈ Nat.primesLE Y, (1 + hk k p) ≤ ∏ p ∈ Nat.primesLE Y, Real.exp (Ck * (1 / (p : ℝ))) := by
                apply prod_le_prod (fun p _ ↦ by have := hk_nonneg k p; linarith)
                intro p hp
                have := hhk p hp
                linarith [Real.add_one_le_exp (Ck * (1 / (p : ℝ))), show Ck / (p : ℝ) = Ck * (1 / p) by ring]
            _ = Real.exp (Ck * S Y) := by rw [← Real.exp_sum, ← mul_sum, S]
end Erdos456Final
namespace Erdos456Final
open Finset Erdos456Avg Erdos456Mertens
lemma U_mono_dvd {g s : ℕ} (hg : g ∣ s) (hs : s ≠ 0) : U g ≤ U s := by
  classical
  have hsub : g.primeFactors ⊆ s.primeFactors := Nat.primeFactors_mono hg hs
  unfold U
  rw [← prod_sdiff hsub]
  have h1 : (1 : ℝ) ≤ ∏ p ∈ s.primeFactors \ g.primeFactors, u p := by
    calc (1 : ℝ) = ∏ _p ∈ s.primeFactors \ g.primeFactors, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod (fun _ _ ↦ zero_le_one) (fun p _ ↦ one_le_u p)
  have h2 : 0 ≤ ∏ p ∈ g.primeFactors, u p := prod_nonneg (fun p _ ↦ by have := one_le_u p; positivity)
  nlinarith
theorem sum_U_pow_div_le (k N : ℕ) (hN : 2 ≤ N) :
    ∑ s ∈ Icc 1 N, U s ^ k / s ≤
      Real.exp (2 + 2 * (4 * k * 3 ^ (k - 1)) + C2) * Real.log N := by
  classical
  set Ck : ℝ := 4 * k * 3 ^ (k - 1) with hCk
  have hCk0 : 0 ≤ Ck := by positivity
  have hW := weighted_harmonic_le N (fun p ↦ u p ^ k) (fun p ↦ by have := one_le_u p; positivity)
  have hlhs : ∑ s ∈ Icc 1 N, U s ^ k / s = ∑ s ∈ Icc 1 N, (∏ p ∈ s.primeFactors, u p ^ k) / s := by
    apply sum_congr rfl; intro s _; rw [U, prod_pow]
  rw [hlhs]
  refine hW.trans ?_
  calc ∏ p ∈ primesLE N, (1 + u p ^ k / ((p : ℝ) - 1))
      ≤ ∏ p ∈ primesLE N, Real.exp (1 / (p : ℝ) + (2 + 2 * Ck) * (1 / (p : ℝ) ^ 2)) := by
        apply prod_le_prod
        · intro p hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
          have := one_le_u p
          have : 0 < (p : ℝ) - 1 := by linarith
          positivity
        · intro p hp
          have hp2 := (mem_primesLE.mp hp).2.two_le
          have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          have h1 := u_pow_sub_le hp2 k
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have key : u p ^ k / ((p : ℝ) - 1) ≤ 1 / (p : ℝ) + (2 + 2 * Ck) * (1 / (p : ℝ) ^ 2) := by
            have hupk : u p ^ k ≤ 1 + Ck / p := by rw [hCk]; linarith
            have hinv : 1 / ((p : ℝ) - 1) ≤ 1 / p + 2 * (1 / (p : ℝ) ^ 2) := by
              rw [div_le_iff₀ hp1]
              have e : (1 / (p : ℝ) + 2 * (1 / (p : ℝ) ^ 2)) * ((p : ℝ) - 1) = 1 + ((p : ℝ) - 2) / (p : ℝ) ^ 2 := by
                field_simp; ring
              rw [e]
              have : 0 ≤ ((p : ℝ) - 2) / (p : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
              linarith
            have hinv2 : 1 / ((p : ℝ) - 1) ≤ 2 / p := by
              rw [div_le_div_iff₀ hp1 (by positivity)]; linarith
            calc u p ^ k / ((p : ℝ) - 1) ≤ (1 + Ck / p) * (1 / ((p : ℝ) - 1)) := by
                  rw [div_eq_mul_one_div]; gcongr
              _ = 1 / ((p : ℝ) - 1) + Ck / p * (1 / ((p : ℝ) - 1)) := by ring
              _ ≤ (1 / p + 2 * (1 / (p : ℝ) ^ 2)) + Ck / p * (2 / p) := by gcongr
              _ = 1 / (p : ℝ) + (2 + 2 * Ck) * (1 / (p : ℝ) ^ 2) := by field_simp; ring
          linarith [Real.add_one_le_exp (1 / (p : ℝ) + (2 + 2 * Ck) * (1 / (p : ℝ) ^ 2))]
    _ = Real.exp (S N + (2 + 2 * Ck) * ∑ p ∈ primesLE N, 1 / (p : ℝ) ^ 2) := by
        rw [← Real.exp_sum, sum_add_distrib, ← mul_sum, S]
    _ ≤ Real.exp (S N + (2 + 2 * Ck)) := by
        apply Real.exp_le_exp.mpr
        have := sum_primes_inv_sq_le N
        nlinarith
    _ = Real.exp (2 + 2 * Ck) * Real.exp (S N) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (2 + 2 * Ck) * (Real.exp C2 * Real.log N) :=
        mul_le_mul_of_nonneg_left (exp_S_le N hN) (Real.exp_pos _).le
    _ = Real.exp (2 + 2 * Ck + C2) * Real.log N := by rw [Real.exp_add (2 + 2 * Ck)]; ring
theorem sum_tau_le (N : ℕ) : ∑ s ∈ Icc 1 N, ((s.divisors.card : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by
  classical
  have h1 : ∑ s ∈ Icc 1 N, ((s.divisors.card : ℕ) : ℝ) = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) := by
    have : ∀ s ∈ Icc 1 N, ((s.divisors.card : ℕ) : ℝ) = ∑ d ∈ Icc 1 N, if d ∣ s then (1 : ℝ) else 0 := by
      intro s hs
      obtain ⟨hs1, hsN⟩ := mem_Icc.mp hs
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hsN⟩, hd⟩
      · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
    rw [sum_congr rfl this, sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have : (Icc 1 N).filter (fun s ↦ d ∣ s) = (Ioc 0 N).filter (fun s ↦ d ∣ s) := by congr 1
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
  rw [h1]
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; simp
  calc ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) ≤ ∑ d ∈ Icc 1 N, (N : ℝ) * (1 / d) := by
        apply sum_le_sum
        intro d hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
        rw [mul_one_div, le_div_iff₀ hd0]
        exact_mod_cast Nat.div_mul_le_self N d
    _ = N * ∑ d ∈ Icc 1 N, (1 : ℝ) / d := by rw [mul_sum]
    _ ≤ N * (1 + Real.log N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := harmonic_le_one_add_log N
        rw [harmonic_eq_sum_Icc] at this
        push_cast at this
        simpa [one_div] using this
lemma G_structure {b X n : ℕ} (hb : 1 ≤ b) (hn : n ∈ Erdos456Goldfeld.Gset b X) :
    2 ≤ n ∧ (Erdos456D.Pmax n).Prime ∧ n = Erdos456D.Pmax n * (n / Erdos456D.Pmax n) ∧
      0 < n / Erdos456D.Pmax n ∧ b * X < (Erdos456D.Pmax n) ^ 2 ∧
      b * (n / Erdos456D.Pmax n) < Erdos456D.Pmax n ∧ n < X ∧
      (n / Erdos456D.Pmax n) * (n / Erdos456D.Pmax n) < X := by
  simp only [Erdos456Goldfeld.Gset, Erdos456Goldfeld.Qset, mem_filter, mem_range] at hn
  obtain ⟨⟨hnX, hn1, _⟩, Q, hQ, hQn, hQX⟩ := hn
  have hn2 : 2 ≤ n := le_trans hQ.two_le (Nat.le_of_dvd (by omega) hQn)
  obtain ⟨hPp, hPn, hPmax⟩ := Erdos456D.Pmax_spec hn2
  set P := Erdos456D.Pmax n
  have hQP : Q ≤ P := hPmax Q hQ hQn
  have hPX : b * X < P ^ 2 := lt_of_lt_of_le hQX (Nat.pow_le_pow_left hQP 2)
  have hns : n = P * (n / P) := (Nat.mul_div_cancel' hPn).symm
  have hs0 : 0 < n / P := Nat.div_pos (Nat.le_of_dvd (by omega) hPn) hPp.pos
  refine ⟨hn2, hPp, hns, hs0, hPX, ?_, hnX, ?_⟩
  ·
    by_contra h
    push_neg at h
    have h1 : P * P ≤ b * (n / P) * P := Nat.mul_le_mul_right P h
    have h2 : b * (n / P) * P = b * n := by rw [mul_assoc, mul_comm (n / P) P, ← hns]
    have h3 : b * n < b * X := Nat.mul_lt_mul_of_pos_left hnX (by omega)
    nlinarith
  ·
    have hsP : n / P < P := by
      by_contra h
      push_neg at h
      have h1 : P * P ≤ P * (n / P) := Nat.mul_le_mul_left P h
      have h3 : b * n < b * X := Nat.mul_lt_mul_of_pos_left hnX (by omega)
      have : P * P ≤ n := by
        calc P * P ≤ P * (n / P) := h1
          _ = n := hns.symm
      nlinarith
    calc (n / P) * (n / P) ≤ P * (n / P) := Nat.mul_le_mul_right _ hsP.le
      _ = n := hns.symm
      _ < X := hnX
end Erdos456Final
end

end
