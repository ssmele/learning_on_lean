import Mathlib

/-! Definitions copied verbatim from formal-conjectures `ErdosProblems/456.lean`. -/
namespace Erdos456
open Nat
noncomputable def p (n : ℕ) : ℕ :=
  sInf { k | k.Prime ∧ k ≡ 1 [MOD n] }
noncomputable def m (n : ℕ) : ℕ :=
  sInf { k | 0 < k ∧ n ∣ totient k }
end Erdos456


-- ===== Sieve2.lean

/-! Two-form sieve, part 1: removing finitely many primes from the one-form bounding sum.
For squarefree `d`, splitting `d = gcd(d, E) * (d / gcd(d, E))` shows
`Σ_{d ≤ w} μ²(d)/φ(d) ≤ (Σ_{e ∣ E} 1/φ(e)) · Σ_{d ≤ w, (d, E) = 1} μ²(d)/φ(d)`. -/

namespace Erdos456Sieve

open Finset

/-- Squarefree `d ≤ w`, as a finset. -/
def sqfreeUpTo (w : ℕ) : Finset ℕ := (Icc 1 w).filter Squarefree

/-- Squarefree `d ≤ w` coprime to `E`. -/
def sqfreeCoprimeUpTo (w E : ℕ) : Finset ℕ := (sqfreeUpTo w).filter (fun d ↦ Nat.Coprime d E)

lemma coprime_div_gcd_of_squarefree {d E : ℕ} (hd : Squarefree d) :
    Nat.Coprime (d / Nat.gcd d E) E := by
  rw [Nat.coprime_comm, Nat.Coprime, ← Nat.Coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpE hpd
  have hg : Nat.gcd d E ∣ d := Nat.gcd_dvd_left d E
  have hd0 : d ≠ 0 := hd.ne_zero
  have hg0 : 0 < Nat.gcd d E := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hd0)
  -- `p ∣ d / gcd` and `p ∣ gcd` (as `p ∣ d` and `p ∣ E`), so `p² ∣ d`.
  have hpd' : p ∣ d := (hpd.trans (Nat.div_dvd_of_dvd hg))
  have hpg : p ∣ Nat.gcd d E := Nat.dvd_gcd hpd' hpE
  have hsq : p * p ∣ d := by
    have := Nat.mul_dvd_mul hpg hpd
    rwa [Nat.mul_div_cancel' hg] at this
  exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hd p hsq))

lemma coprime_gcd_div_of_squarefree {d E : ℕ} (hd : Squarefree d) :
    Nat.Coprime (Nat.gcd d E) (d / Nat.gcd d E) := by
  have hg : Nat.gcd d E ∣ d := Nat.gcd_dvd_left d E
  have := Nat.coprime_of_squarefree_mul (by rw [Nat.div_mul_cancel hg]; exact hd)
  exact this.symm

/-- Removing the primes of `E` from the one-form bounding sum costs at most the factor
`Σ_{e ∣ E} 1/φ(e)`. -/
theorem sum_le_divisor_factor_mul (w E : ℕ) (hE : E ≠ 0) :
    ∑ d ∈ sqfreeUpTo w, (1 : ℝ) / d.totient ≤
      (∑ e ∈ E.divisors, (1 : ℝ) / e.totient) *
        ∑ d ∈ sqfreeCoprimeUpTo w E, (1 : ℝ) / d.totient := by
  classical
  rw [sum_mul_sum]
  -- Map each squarefree `d` to the pair `(gcd d E, d / gcd d E)`.
  let f : ℕ → ℕ × ℕ := fun d ↦ (Nat.gcd d E, d / Nat.gcd d E)
  have hinj : Set.InjOn f (sqfreeUpTo w : Set ℕ) := by
    intro d _ d' _ h
    simp only [f, Prod.mk.injEq] at h
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d E)
    have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d' E)
    calc d = d.gcd E * (d / d.gcd E) := h1.symm
      _ = d'.gcd E * (d' / d'.gcd E) := by rw [h.2, h.1]
      _ = d' := h2
  have hmaps : ∀ d ∈ sqfreeUpTo w, f d ∈ E.divisors ×ˢ sqfreeCoprimeUpTo w E := by
    intro d hd
    simp only [sqfreeUpTo, mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, hdw⟩, hsq⟩ := hd
    have hg : Nat.gcd d E ∣ d := Nat.gcd_dvd_left d E
    have hg0 : 0 < Nat.gcd d E := Nat.gcd_pos_of_pos_left _ (by omega)
    have hq1 : 1 ≤ d / Nat.gcd d E := Nat.div_pos (Nat.le_of_dvd (by omega) hg) hg0
    simp only [f, mem_product, Nat.mem_divisors, sqfreeCoprimeUpTo, sqfreeUpTo, mem_filter,
      mem_Icc]
    refine ⟨⟨Nat.gcd_dvd_right d E, hE⟩, ⟨⟨hq1, (Nat.div_le_self _ _).trans hdw⟩,
      hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hg)⟩, coprime_div_gcd_of_squarefree hsq⟩
  have hval : ∀ d ∈ sqfreeUpTo w, (1 : ℝ) / d.totient =
      (fun p : ℕ × ℕ ↦ (1 : ℝ) / p.1.totient * ((1 : ℝ) / p.2.totient)) (f d) := by
    intro d hd
    simp only [sqfreeUpTo, mem_filter] at hd
    simp only [f]
    have hcop := coprime_gcd_div_of_squarefree (E := E) hd.2
    rw [one_div_mul_one_div, ← Nat.cast_mul, ← Nat.totient_mul hcop,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left d E)]
  calc ∑ d ∈ sqfreeUpTo w, (1 : ℝ) / d.totient
      = ∑ p ∈ (sqfreeUpTo w).image f,
          (1 : ℝ) / p.1.totient * ((1 : ℝ) / p.2.totient) := by
        rw [sum_image hinj]
        exact sum_congr rfl hval
    _ ≤ ∑ p ∈ E.divisors ×ˢ sqfreeCoprimeUpTo w E,
          (1 : ℝ) / p.1.totient * ((1 : ℝ) / p.2.totient) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
          exact hmaps d hd
        · intro p _ _
          positivity
    _ = _ := by rw [sum_product]

end Erdos456Sieve



-- ===== Sieve2b.lean

/-! Two-form sieve, part 2: the coprime splitting bound for the main term.
If the two-form weights satisfy `G l ≥ τ(l)/φ(l)` on the divisors of a squarefree `P`, then
`Σ_{l ∣ P, l ≤ W²} G l ≥ (1 - κ) (Σ_{a ∣ P, a ≤ W} 1/φ(a))²` with `κ = Σ_{p ∣ P} 1/(p-1)²`. -/

namespace Erdos456Sieve

open Finset

/-- Divisors of `P` up to `W`. -/
def divUpTo (P W : ℕ) : Finset ℕ := P.divisors.filter (· ≤ W)

/-- The one-form sum `Σ_{a ∣ P, a ≤ W} 1/φ(a)`. -/
noncomputable def oneSum (P W : ℕ) : ℝ := ∑ a ∈ divUpTo P W, (1 : ℝ) / a.totient

lemma totient_mul_div_of_squarefree {l a : ℕ} (hl : Squarefree l) (ha : a ∣ l) :
    a.totient * (l / a).totient = l.totient := by
  have hcop : Nat.Coprime a (l / a) :=
    Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' ha]; exact hl)
  rw [← Nat.totient_mul hcop, Nat.mul_div_cancel' ha]

/-- Coprime pairs of small divisors inject into (divisor, sub-divisor) pairs below `W²`. -/
lemma coprime_pairs_le (P W : ℕ) (hP : Squarefree P) (G : ℕ → ℝ)
    (hG : ∀ l ∈ P.divisors, (l.divisors.card : ℝ) / l.totient ≤ G l) :
    ∑ x ∈ (divUpTo P W ×ˢ divUpTo P W).filter (fun x ↦ Nat.Coprime x.1 x.2),
        (1 : ℝ) / x.1.totient * ((1 : ℝ) / x.2.totient) ≤
      ∑ l ∈ P.divisors.filter (· ≤ W ^ 2), G l := by
  classical
  set L := P.divisors.filter (· ≤ W ^ 2) with hL
  -- Right side dominates `Σ_{l ∈ L} Σ_{a ∣ l} 1/φ(l)`.
  have hR : ∑ x ∈ L.sigma (fun l ↦ l.divisors), (1 : ℝ) / x.1.totient ≤ ∑ l ∈ L, G l := by
    rw [sum_sigma]
    apply sum_le_sum
    intro l hl
    show ∑ _s ∈ l.divisors, (1 : ℝ) / l.totient ≤ G l
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_one_div]
    exact hG l (mem_filter.mp hl).1
  refine le_trans ?_ hR
  let f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun x ↦ ⟨x.1 * x.2, x.1⟩
  have hinj : Set.InjOn f ↑((divUpTo P W ×ˢ divUpTo P W).filter
      (fun x ↦ Nat.Coprime x.1 x.2)) := by
    intro x hx y hy hxy
    simp only [f, Sigma.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h2' : x.1 = y.1 := eq_of_heq h2
    simp only [coe_filter, mem_product, divUpTo, mem_filter, Nat.mem_divisors,
      Set.mem_setOf_eq] at hx hy
    have hx0 : x.1 ≠ 0 := fun h0 ↦
      hx.1.1.1.2 (Nat.eq_zero_of_zero_dvd (h0 ▸ hx.1.1.1.1))
    apply Prod.ext h2'
    rw [h2'] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (h2' ▸ hx0)) h1
  calc ∑ x ∈ (divUpTo P W ×ˢ divUpTo P W).filter (fun x ↦ Nat.Coprime x.1 x.2),
          (1 : ℝ) / x.1.totient * ((1 : ℝ) / x.2.totient)
      = ∑ y ∈ ((divUpTo P W ×ˢ divUpTo P W).filter (fun x ↦ Nat.Coprime x.1 x.2)).image f,
          (1 : ℝ) / y.1.totient := by
        rw [sum_image hinj]
        apply sum_congr rfl
        intro x hx
        simp only [mem_filter] at hx
        simp only [f]
        rw [one_div_mul_one_div, ← Nat.cast_mul, ← Nat.totient_mul hx.2]
    _ ≤ ∑ x ∈ L.sigma (fun l ↦ l.divisors), (1 : ℝ) / x.1.totient := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          simp only [mem_filter, mem_product, divUpTo, Nat.mem_divisors] at hx
          obtain ⟨⟨⟨⟨ha, hP0⟩, haW⟩, ⟨⟨hc, _⟩, hcW⟩⟩, hcop⟩ := hx
          simp only [f, mem_sigma, hL, mem_filter, Nat.mem_divisors]
          refine ⟨⟨⟨hcop.mul_dvd_of_dvd_of_dvd ha hc, hP0⟩, ?_⟩, ?_, ?_⟩
          · calc x.1 * x.2 ≤ W * W := Nat.mul_le_mul haW hcW
              _ = W ^ 2 := (sq W).symm
          · exact dvd_mul_right _ _
          · intro h0
            rcases Nat.mul_eq_zero.mp h0 with h | h
            · rw [h] at ha; exact hP0 (Nat.eq_zero_of_zero_dvd ha)
            · rw [h] at hc; exact hP0 (Nat.eq_zero_of_zero_dvd hc)
        · intro y _ _
          positivity

/-- Multiples of `p` among the small divisors cost a factor `1/(p-1)`. -/
lemma sum_multiples_le (P W p : ℕ) (hP : Squarefree P) (hp : p.Prime) :
    ∑ a ∈ (divUpTo P W).filter (p ∣ ·), (1 : ℝ) / a.totient ≤
      (1 / ((p : ℝ) - 1)) * oneSum P W := by
  classical
  unfold oneSum
  rw [mul_sum]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hinj : Set.InjOn (fun a ↦ a / p) ↑((divUpTo P W).filter (p ∣ ·)) := by
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb
    simp only at hab
    rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
  calc ∑ a ∈ (divUpTo P W).filter (p ∣ ·), (1 : ℝ) / a.totient
      = ∑ a ∈ (divUpTo P W).filter (p ∣ ·), 1 / ((p : ℝ) - 1) * (1 / (a / p).totient) := by
        apply sum_congr rfl
        intro a ha
        simp only [mem_filter, divUpTo, Nat.mem_divisors] at ha
        obtain ⟨⟨⟨haP, hP0⟩, _⟩, hpa⟩ := ha
        have hsq : Squarefree a := hP.squarefree_of_dvd haP
        have ht := totient_mul_div_of_squarefree hsq hpa
        rw [Nat.totient_prime hp] at ht
        rw [← ht, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
        field_simp
    _ = ∑ b ∈ ((divUpTo P W).filter (p ∣ ·)).image (fun a ↦ a / p),
          1 / ((p : ℝ) - 1) * (1 / b.totient) := by
        rw [sum_image hinj]
    _ ≤ ∑ b ∈ divUpTo P W, 1 / ((p : ℝ) - 1) * (1 / b.totient) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro b hb
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
          simp only [mem_filter, divUpTo, Nat.mem_divisors] at ha ⊢
          obtain ⟨⟨⟨haP, hP0⟩, haW⟩, hpa⟩ := ha
          exact ⟨⟨(Nat.div_dvd_of_dvd hpa).trans haP, hP0⟩, (Nat.div_le_self a p).trans haW⟩
        · intro b _ _
          have : (0 : ℝ) < p - 1 := by linarith
          positivity

/-- The coprime splitting bound. -/
theorem main_term_bound (P W : ℕ) (hP : Squarefree P) (G : ℕ → ℝ)
    (hG : ∀ l ∈ P.divisors, (l.divisors.card : ℝ) / l.totient ≤ G l) :
    (1 - ∑ p ∈ P.primeFactors, (1 / ((p : ℝ) - 1)) ^ 2) * oneSum P W ^ 2 ≤
      ∑ l ∈ P.divisors.filter (· ≤ W ^ 2), G l := by
  classical
  set D := divUpTo P W
  set F : ℕ × ℕ → ℝ := fun x ↦ (1 : ℝ) / x.1.totient * ((1 : ℝ) / x.2.totient) with hF
  have hFnn : ∀ x, 0 ≤ F x := fun x ↦ by simp only [hF]; positivity
  -- Full square splits into coprime and non-coprime pairs.
  have hsq : oneSum P W ^ 2 = ∑ x ∈ D ×ˢ D, F x := by
    unfold oneSum
    rw [sq, sum_mul_sum, sum_product]
  have hsplit : ∑ x ∈ D ×ˢ D, F x =
      ∑ x ∈ (D ×ˢ D).filter (fun x ↦ Nat.Coprime x.1 x.2), F x +
        ∑ x ∈ (D ×ˢ D).filter (fun x ↦ ¬ Nat.Coprime x.1 x.2), F x :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  -- Non-coprime pairs share a prime factor of `P`.
  have hnon : ∑ x ∈ (D ×ˢ D).filter (fun x ↦ ¬ Nat.Coprime x.1 x.2), F x ≤
      ∑ p ∈ P.primeFactors, (1 / ((p : ℝ) - 1)) ^ 2 * oneSum P W ^ 2 := by
    calc ∑ x ∈ (D ×ˢ D).filter (fun x ↦ ¬ Nat.Coprime x.1 x.2), F x
        ≤ ∑ x ∈ (D ×ˢ D).filter (fun x ↦ ¬ Nat.Coprime x.1 x.2),
            ∑ p ∈ P.primeFactors, (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0) := by
          apply sum_le_sum
          intro x hx
          simp only [mem_filter, mem_product, D, divUpTo, Nat.mem_divisors] at hx
          obtain ⟨⟨⟨⟨ha, hP0⟩, _⟩, _⟩, hnc⟩ := hx
          obtain ⟨p, hp, hpa, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
          have hpP : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa.trans ha, hP0⟩
          calc F x = (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0) := by rw [if_pos ⟨hpa, hpc⟩]
            _ ≤ _ := single_le_sum (f := fun q ↦ if q ∣ x.1 ∧ q ∣ x.2 then F x else 0)
                (fun q _ ↦ by split_ifs <;> simp [hFnn]) hpP
      _ ≤ ∑ x ∈ D ×ˢ D, ∑ p ∈ P.primeFactors, (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro x _ _
          exact sum_nonneg (fun q _ ↦ by split_ifs <;> simp [hFnn])
      _ = ∑ p ∈ P.primeFactors, ∑ x ∈ D ×ˢ D, (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0) :=
          sum_comm
      _ ≤ _ := by
          apply sum_le_sum
          intro p hpP
          have hp : p.Prime := Nat.prime_of_mem_primeFactors hpP
          have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
          have hm := sum_multiples_le P W p hP hp
          have hm0 : 0 ≤ ∑ a ∈ D.filter (p ∣ ·), (1 : ℝ) / a.totient :=
            sum_nonneg (fun _ _ ↦ by positivity)
          calc ∑ x ∈ D ×ˢ D, (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0)
              = ∑ x ∈ D.filter (p ∣ ·) ×ˢ D.filter (p ∣ ·), F x := by
                rw [← sum_filter]
                apply sum_congr _ (fun _ _ ↦ rfl)
                ext x
                simp only [mem_filter, mem_product]
                tauto
            _ = (∑ a ∈ D.filter (p ∣ ·), (1 : ℝ) / a.totient) ^ 2 := by
                rw [sq, sum_mul_sum, sum_product]
            _ ≤ ((1 / ((p : ℝ) - 1)) * oneSum P W) ^ 2 := by
                exact pow_le_pow_left₀ hm0 hm 2
            _ = _ := by ring
  have hcop := coprime_pairs_le P W hP G hG
  rw [← sum_mul] at hnon
  rw [sub_mul, one_mul]
  linarith [hsq, hsplit, hnon, hcop]

/-- Telescoping: `Σ_{5 ≤ m ≤ N} 1/(m-1)² ≤ 1/3 - 1/(N-1)` for `N ≥ 4`. -/
lemma sum_Icc_inv_sq_le (N : ℕ) (hN : 4 ≤ N) :
    ∑ m ∈ Icc 5 N, (1 / ((m : ℝ) - 1)) ^ 2 ≤ 1 / 3 - 1 / ((N : ℝ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    have h1 : (0 : ℝ) < N - 1 := by linarith
    have h2 : (0 : ℝ) < N := by linarith
    have key : (1 / ((N : ℝ) + 1 - 1)) ^ 2 ≤ 1 / ((N : ℝ) - 1) - 1 / ((N : ℝ) + 1 - 1) := by
      rw [show (N : ℝ) + 1 - 1 = N by ring, div_pow, one_pow, div_sub_div _ _ h1.ne' h2.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- For primes at least `5`, the overlap constant `κ = Σ 1/(p-1)²` is at most `1/3`. -/
theorem kappa_le_third (S : Finset ℕ) (hS : ∀ p ∈ S, 5 ≤ p) :
    ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ^ 2 ≤ 1 / 3 := by
  set N := max 4 (S.sup id) with hNdef
  have hsub : S ⊆ Icc 5 N := by
    intro p hp
    simp only [mem_Icc]
    exact ⟨hS p hp, le_trans (le_sup (f := id) hp) (le_max_right _ _)⟩
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  calc ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ^ 2
      ≤ ∑ m ∈ Icc 5 N, (1 / ((m : ℝ) - 1)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ 1 / 3 - 1 / ((N : ℝ) - 1) := sum_Icc_inv_sq_le N hN4
    _ ≤ 1 / 3 := by
        have : (0 : ℝ) < N - 1 := by linarith
        have : 0 < 1 / ((N : ℝ) - 1) := by positivity
        linarith

/-- The main-term bound with explicit constant: if every prime factor of `P` is at least `5`,
the two-form bounding sum is at least `(2/3)` times the square of the one-form sum. -/
theorem main_term_bound_two_thirds (P W : ℕ) (hP : Squarefree P)
    (h5 : ∀ p ∈ P.primeFactors, 5 ≤ p) (G : ℕ → ℝ)
    (hG : ∀ l ∈ P.divisors, (l.divisors.card : ℝ) / l.totient ≤ G l) :
    (2 / 3) * oneSum P W ^ 2 ≤ ∑ l ∈ P.divisors.filter (· ≤ W ^ 2), G l := by
  have hk := kappa_le_third P.primeFactors h5
  have hm := main_term_bound P W hP G hG
  have hsq : 0 ≤ oneSum P W ^ 2 := sq_nonneg _
  nlinarith

end Erdos456Sieve



-- ===== Sieve2c.lean

/-! Two-form sieve, part 3: the Chinese remainder count. For squarefree `d` whose primes divide
none of `i`, `b`, `b - i`, exactly `2 ^ ω(d)` residues `r` mod `d` have `d ∣ (i r + 1)(b r + 1)`. -/

namespace Erdos456Sieve

open Finset

/-- Roots of `(i x + 1)(b x + 1)` in `ZMod d`. -/
def zroots (i b d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter (fun x : ZMod d ↦ ((i : ZMod d) * x + 1) * ((b : ZMod d) * x + 1) = 0)

/-- Residues `r < d` with `d ∣ (i r + 1)(b r + 1)`. -/
def rroots (i b d : ℕ) : Finset ℕ := (range d).filter (fun r ↦ d ∣ (i * r + 1) * (b * r + 1))

lemma card_rroots_eq (i b d : ℕ) [NeZero d] : (rroots i b d).card = (zroots i b d).card := by
  refine card_bij (fun (r : ℕ) _ ↦ ((r : ℕ) : ZMod d)) ?_ ?_ ?_
  · intro r hr
    simp only [rroots, mem_filter, mem_range] at hr
    simp only [zroots, mem_filter, mem_univ, true_and]
    have := (ZMod.natCast_eq_zero_iff ((i * r + 1) * (b * r + 1)) d).mpr hr.2
    push_cast at this
    exact this
  · intro r hr s hs h
    simp only [rroots, mem_filter, mem_range] at hr hs
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hs.1] at h
    exact h
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [zroots, mem_filter, mem_univ, true_and] at hx
    simp only [rroots, mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx

/-- The root count is multiplicative over coprime moduli. -/
lemma card_zroots_mul (i b m n : ℕ) [NeZero m] [NeZero n] (h : Nat.Coprime m n) :
    have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    (zroots i b (m * n)).card = (zroots i b m).card * (zroots i b n).card := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [← card_product]
  let e := ZMod.chineseRemainder h
  apply card_bij (fun x _ ↦ e x)
  · intro x hx
    simp only [zroots, mem_filter, mem_univ, true_and, mem_product] at hx ⊢
    have h1 := congrArg e hx
    rw [map_zero, map_mul, map_add, map_add, map_mul, map_mul, map_one, map_natCast,
      map_natCast] at h1
    have hfst := congrArg Prod.fst h1
    have hsnd := congrArg Prod.snd h1
    simp only [Prod.fst_mul, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero,
      Prod.snd_mul, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero] at hfst hsnd
    exact ⟨hfst, hsnd⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    simp only [zroots, mem_filter, mem_univ, true_and, mem_product] at hy ⊢
    apply e.injective
    rw [map_zero, map_mul, map_add, map_add, map_mul, map_mul, map_one, map_natCast,
      map_natCast, RingEquiv.apply_symm_apply]
    ext
    · simp only [Prod.fst_mul, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero]
      exact hy.1
    · simp only [Prod.snd_mul, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero]
      exact hy.2

/-- At a prime with `p ∤ i`, `p ∤ b` and `i ≢ b`, there are exactly two roots. -/
lemma card_zroots_prime (i b p : ℕ) [hp : Fact p.Prime] (hi : (i : ZMod p) ≠ 0)
    (hb : (b : ZMod p) ≠ 0) (hib : (i : ZMod p) ≠ (b : ZMod p)) :
    (zroots i b p).card = 2 := by
  have hz : zroots i b p = {-(i : ZMod p)⁻¹, -(b : ZMod p)⁻¹} := by
    ext x
    simp only [zroots, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero]
    constructor
    · rintro (h | h)
      · left
        field_simp
        linear_combination h
      · right
        field_simp
        linear_combination h
    · rintro (h | h)
      · left
        rw [h]
        field_simp
        ring
      · right
        rw [h]
        field_simp
        ring
  rw [hz, card_pair]
  intro h
  apply hib
  exact inv_injective (neg_injective h)

/-- For squarefree `d` whose primes are all good, there are `2 ^ ω(d)` roots. -/
theorem card_rroots_squarefree (i b : ℕ) :
    ∀ d : ℕ, Squarefree d →
      (∀ p, p.Prime → p ∣ d → ¬ p ∣ i ∧ ¬ p ∣ b ∧ ((i : ZMod p) ≠ (b : ZMod p))) →
      (rroots i b d).card = 2 ^ d.primeFactors.card := by
  intro d
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hsq hgood
    have hk1 : k = 1 := by
      by_contra hne
      have : p * p ∣ p ^ k := by
        rw [← pow_two]; exact pow_dvd_pow p (by omega)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
    subst hk1
    rw [pow_one] at hsq hgood ⊢
    have hpp : p.Prime := hp
    have : Fact p.Prime := ⟨hpp⟩
    obtain ⟨hi, hb, hib⟩ := hgood p hpp dvd_rfl
    rw [card_rroots_eq, card_zroots_prime i b p
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) (by rwa [Ne, ZMod.natCast_eq_zero_iff]) hib,
      hpp.primeFactors, card_singleton, pow_one]
  | zero =>
    intro hsq
    exact absurd hsq not_squarefree_zero
  | one =>
    intro _ _
    simp [rroots]
  | coprime m n hm hn hmn ihm ihn =>
    intro hsq hgood
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero (m * n) := ⟨by positivity⟩
    have hsm : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_right m n)
    have hsn : Squarefree n := hsq.squarefree_of_dvd (dvd_mul_left n m)
    have hm' := ihm hsm (fun p hp hpm ↦ hgood p hp (hpm.trans (dvd_mul_right m n)))
    have hn' := ihn hsn (fun p hp hpn ↦ hgood p hp (hpn.trans (dvd_mul_left n m)))
    rw [card_rroots_eq] at hm' hn' ⊢
    rw [card_zroots_mul i b m n hmn, hm', hn', ← pow_add,
      Nat.Coprime.primeFactors_mul hmn, card_union_of_disjoint
        (Nat.Coprime.disjoint_primeFactors hmn)]

lemma dvd_iff_mod (i b d n : ℕ) :
    d ∣ (i * n + 1) * (b * n + 1) ↔ d ∣ (i * (n % d) + 1) * (b * (n % d) + 1) := by
  have h : n ≡ n % d [MOD d] := (Nat.mod_modEq n d).symm
  have hf : (i * n + 1) * (b * n + 1) ≡ (i * (n % d) + 1) * (b * (n % d) + 1) [MOD d] :=
    ((h.mul_left i).add_right 1).mul ((h.mul_left b).add_right 1)
  exact hf.dvd_iff dvd_rfl

/-- Counting `n < X` with `d ∣ (i n + 1)(b n + 1)`: the root count times `X / d`, up to an
error of at most the root count. -/
theorem count_approx (i b d X : ℕ) (hd : 0 < d) :
    |((((range X).filter (fun n ↦ d ∣ (i * n + 1) * (b * n + 1))).card : ℕ) : ℝ) -
        (rroots i b d).card * X / d| ≤ (rroots i b d).card := by
  classical
  set R := rroots i b d with hR
  -- Split by residue class.
  have hsplit : (range X).filter (fun n ↦ d ∣ (i * n + 1) * (b * n + 1)) =
      R.biUnion (fun r ↦ (range X).filter (fun n ↦ n % d = r)) := by
    ext n
    simp only [mem_filter, mem_biUnion, hR, rroots, mem_range]
    constructor
    · rintro ⟨hn, hdv⟩
      exact ⟨n % d, ⟨Nat.mod_lt n hd, (dvd_iff_mod i b d n).mp hdv⟩, hn, rfl⟩
    · rintro ⟨r, ⟨_, hdv⟩, hn, rfl⟩
      exact ⟨hn, (dvd_iff_mod i b d n).mpr hdv⟩
  have hdisj : (↑R : Set ℕ).PairwiseDisjoint (fun r ↦ (range X).filter (fun n ↦ n % d = r)) := by
    intro r _ s _ hrs
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [mem_filter] at hn hn'
    exact hrs (hn.2.symm.trans hn'.2)
  -- Each residue class below `d` has `X / d` or `X / d + 1` elements.
  have hclass : ∀ r ∈ R, ((range X).filter (fun n ↦ n % d = r)).card = X / d +
      (if r % d < X % d then 1 else 0) := by
    intro r hr
    have hrd : r < d := by simp only [hR, rroots, mem_filter, mem_range] at hr; exact hr.1
    rw [← Nat.count_modEq_card (b := X) (hr := hd) r, Nat.count_eq_card_filter_range]
    congr 1
    ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hrd]
  rw [hsplit, card_biUnion hdisj, sum_congr rfl hclass, sum_add_distrib, sum_const, smul_eq_mul]
  have hX : (X : ℝ) / d - (X / d : ℕ) ∈ Set.Ico (0 : ℝ) 1 := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    constructor
    · rw [sub_nonneg, le_div_iff₀ hdR]
      exact_mod_cast Nat.div_mul_le_self X d
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
      have h' : (X : ℝ) < ((X / d : ℕ) : ℝ) * d + d := by
        exact_mod_cast Nat.lt_div_mul_add (a := X) hd
      rw [add_mul, one_mul]
      linarith
  have ht : (∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) ≤ R.card := by
    calc (∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) ≤ ∑ _r ∈ R, 1 :=
          sum_le_sum (fun r _ ↦ by split_ifs <;> omega)
      _ = R.card := by simp
  push_cast
  have ht' : ((∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) : ℝ) ≤ R.card := by
    exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ ((∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) : ℝ) := by positivity
  push_cast at ht' ht0
  obtain ⟨h0, h1⟩ := hX
  have hRc : (0 : ℝ) ≤ R.card := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.le hRc, mul_nonneg hRc h0,
    show (R.card : ℝ) * X / d = R.card * ((X : ℝ) / d) by ring]

end Erdos456Sieve



-- ===== Avg.lean

/-! Averaging the singular factor of the two-form sieve, part 1:
`F(E) = Σ_{e ∣ E} 1/φ(e) ≤ U(E) = ∏_{p ∣ E} (1 + p/(p-1)²)`. -/

namespace Erdos456Avg

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

/-- `1/φ` as an arithmetic function. -/
noncomputable def phiInv : ArithmeticFunction ℝ := ⟨fun n ↦ ((n.totient : ℝ))⁻¹, by simp⟩

lemma phiInv_apply (n : ℕ) : phiInv n = ((n.totient : ℝ))⁻¹ := rfl

lemma isMultiplicative_phiInv : phiInv.IsMultiplicative := by
  refine ⟨by simp [phiInv_apply], fun {m n} hmn ↦ ?_⟩
  simp only [phiInv_apply, Nat.totient_mul hmn, Nat.cast_mul, mul_inv]

/-- The local factor `u_p = 1 + p/(p-1)²`. -/
noncomputable def u (p : ℕ) : ℝ := 1 + p / ((p : ℝ) - 1) ^ 2

/-- `U(m) = ∏_{p ∣ m} u_p`. -/
noncomputable def U (m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, u p

lemma one_le_u (p : ℕ) : 1 ≤ u p := by
  unfold u
  have : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
  linarith

lemma one_le_U (m : ℕ) : 1 ≤ U m := by
  calc (1 : ℝ) = ∏ _p ∈ m.primeFactors, (1 : ℝ) := by simp
    _ ≤ U m := prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun p _ ↦ one_le_u p)

lemma U_nonneg (m : ℕ) : 0 ≤ U m := zero_le_one.trans (one_le_U m)

/-- The divisor sum `Σ_{e ∣ n} 1/φ(e)`. -/
noncomputable def F (n : ℕ) : ℝ := ∑ e ∈ n.divisors, (1 : ℝ) / e.totient

lemma F_eq (n : ℕ) : F n = (phiInv * (ζ : ArithmeticFunction ℝ)) n := by
  rw [coe_mul_zeta_apply, F]
  simp [phiInv_apply]

/-- At a prime power, the divisor sum is at most `u_p`. -/
lemma F_prime_pow_le {p : ℕ} (hp : p.Prime) (k : ℕ) : F (p ^ k) ≤ u p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  rw [F, Nat.divisors_prime_pow hp, sum_map]
  simp only [Function.Embedding.coeFn_mk]
  -- Split off `j = 0`, the rest is a geometric series.
  rcases k with _ | k
  · simp [u]; positivity
  rw [sum_range_succ', pow_zero, Nat.totient_one, Nat.cast_one, div_one]
  have hterm : ∀ j ∈ range (k + 1), (1 : ℝ) / (p ^ (j + 1)).totient =
      (1 / ((p : ℝ) - 1)) * (1 / (p : ℝ)) ^ j := by
    intro j _
    rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le,
      Nat.cast_one, one_div_pow]
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  have hr : (1 / (p : ℝ)) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by linarith)]; linarith
  rw [geom_sum_eq hr]
  have hr0 : 0 < (1 / (p : ℝ)) := by positivity
  have hpow : 0 < (1 / (p : ℝ)) ^ (k + 1) := pow_pos hr0 _
  unfold u
  set t := (1 / (p : ℝ)) ^ (k + 1) with ht
  have h1 : (t - 1) / (1 / (p : ℝ) - 1) = p * (1 - t) / (p - 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hden : 1 / (p : ℝ) - 1 = -((p - 1) / p) := by field_simp; ring
    rw [hden, div_neg, div_div_eq_mul_div]
    field_simp
    ring
  rw [h1, show 1 / ((p : ℝ) - 1) * (p * (1 - t) / (p - 1)) = p * (1 - t) / (p - 1) ^ 2 by
    field_simp]
  have : p * (1 - t) / ((p : ℝ) - 1) ^ 2 ≤ p / ((p : ℝ) - 1) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  linarith

/-- `F(n) ≤ U(n)` for `n ≠ 0`. -/
theorem F_le_U {n : ℕ} (hn : n ≠ 0) : F n ≤ U n := by
  have hmul : (phiInv * (ζ : ArithmeticFunction ℝ)).IsMultiplicative :=
    isMultiplicative_phiInv.mul isMultiplicative_zeta.natCast
  rw [F_eq, hmul.multiplicative_factorization _ hn, U, Nat.prod_factorization_eq_prod_primeFactors]
  apply prod_le_prod₀
  · intro p _
    rw [← F_eq, F]
    exact sum_nonneg (fun _ _ ↦ by positivity)
  · intro p hp
    rw [← F_eq]
    exact F_prime_pow_le (Nat.prime_of_mem_primeFactors hp) _

lemma U_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : U (a * b) ≤ U a * U b := by
  classical
  unfold U
  rw [Nat.primeFactors_mul ha hb, ← prod_union_inter]
  have h1 : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors, u p := by
    calc (1 : ℝ) = ∏ _p ∈ a.primeFactors ∩ b.primeFactors, (1 : ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun p _ ↦ one_le_u p)
  have h0 : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, u p :=
    prod_nonneg (fun p _ ↦ zero_le_one.trans (one_le_u p))
  nlinarith

lemma u_le_three {p : ℕ} (hp : 2 ≤ p) : u p ≤ 3 := by
  unfold u
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
  rw [show (3 : ℝ) = 1 + 2 by norm_num, add_le_add_iff_left, div_le_iff₀ h1]
  nlinarith

lemma pow_sub_one_le (x : ℝ) (hx : 1 ≤ x) (k : ℕ) : x ^ k - 1 ≤ k * x ^ (k - 1) * (x - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at ih ⊢
      push_cast at ih ⊢
      have hxk : 1 ≤ x ^ k := one_le_pow₀ hx
      have hxk1 : x ^ (k + 1) = x * x ^ k := by ring
      have hxk2 : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by ring
      rw [hxk2]
      have h1 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ x)
      have hxk' : 1 ≤ x ^ (k + 1) := one_le_pow₀ hx
      have h2 : x - 1 ≤ x ^ (k + 1) * (x - 1) := by nlinarith
      have e : x * ((k + 1) * x ^ k * (x - 1)) = (k + 1) * x ^ (k + 1) * (x - 1) := by
        rw [hxk1]; ring
      have e2 : x * (x ^ (k + 1) - 1) = x * x ^ (k + 1) - x := by ring
      nlinarith

/-- `1/(m-1)²` summed over `2 ≤ m ≤ N` is at most `2 - 1/(N-1)`. -/
lemma sum_Icc_two_inv_sq_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ m ∈ Icc 2 N, (1 / ((m : ℝ) - 1)) ^ 2 ≤ 2 - 1 / ((N : ℝ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    have h1 : (0 : ℝ) < N - 1 := by linarith
    have h2 : (0 : ℝ) < N := by linarith
    have key : (1 / ((N : ℝ) + 1 - 1)) ^ 2 ≤ 1 / ((N : ℝ) - 1) - 1 / ((N : ℝ) + 1 - 1) := by
      rw [show (N : ℝ) + 1 - 1 = N by ring, div_pow, one_pow, div_sub_div _ _ h1.ne' h2.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **Moment bound.** `Σ_{1 ≤ m ≤ M} U(m)^k ≤ exp(2 k 3^(k-1)) · M`. -/
theorem sum_U_pow_le (M k : ℕ) :
    ∑ m ∈ Icc 1 M, U m ^ k ≤ Real.exp (2 * (k * 3 ^ (k - 1))) * M := by
  classical
  set T := (Icc 2 M).filter Nat.Prime with hT
  set a : ℕ → ℝ := fun p ↦ u p ^ k - 1 with ha
  have ha0 : ∀ p, 0 ≤ a p := fun p ↦ by
    simp only [ha]; have := one_le_pow₀ (n := k) (one_le_u p); linarith
  -- `U(m)^k = Σ_{S ⊆ pf(m)} ∏_{p ∈ S} a p`.
  have hexp : ∀ m, U m ^ k = ∑ S ∈ m.primeFactors.powerset, ∏ p ∈ S, a p := by
    intro m
    rw [U, ← prod_pow, ← prod_one_add]
    apply prod_congr rfl
    intro p _
    simp only [ha]; ring
  have hsub : ∀ m ∈ Icc 1 M, m.primeFactors ⊆ T := by
    intro m hm p hp
    simp only [mem_Icc] at hm
    simp only [hT, mem_filter, mem_Icc]
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨⟨hpp.two_le, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hm.2⟩, hpp⟩
  calc ∑ m ∈ Icc 1 M, U m ^ k
      = ∑ m ∈ Icc 1 M, ∑ S ∈ T.powerset,
          if S ⊆ m.primeFactors then ∏ p ∈ S, a p else 0 := by
        apply sum_congr rfl
        intro m hm
        rw [hexp, ← sum_filter]
        apply sum_congr _ (fun _ _ ↦ rfl)
        ext S
        simp only [mem_powerset, mem_filter]
        exact ⟨fun h ↦ ⟨h.trans (hsub m hm), h⟩, fun h ↦ h.2⟩
    _ = ∑ S ∈ T.powerset, (∏ p ∈ S, a p) *
          ((Icc 1 M).filter (fun m ↦ S ⊆ m.primeFactors)).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro S _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ S ∈ T.powerset, (∏ p ∈ S, a p) * (M / ∏ p ∈ S, (p : ℝ)) := by
        apply sum_le_sum
        intro S hS
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun p _ ↦ ha0 p))
        have hSprime : ∀ p ∈ S, p.Prime := fun p hp ↦
          (mem_filter.mp ((mem_powerset.mp hS) hp)).2
        have hpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) :=
          prod_pos (fun p hp ↦ by exact_mod_cast (hSprime p hp).pos)
        -- `S ⊆ pf(m)` forces `∏ S ∣ m`.
        have hcard : ((Icc 1 M).filter (fun m ↦ S ⊆ m.primeFactors)).card ≤
            ((Ioc 0 M).filter (fun m ↦ (∏ p ∈ S, p) ∣ m)).card := by
          apply card_le_card
          intro m hm
          simp only [mem_filter, mem_Icc, mem_Ioc] at hm ⊢
          refine ⟨⟨by omega, hm.1.2⟩, ?_⟩
          exact (prod_dvd_prod_of_subset _ _ _ hm.2).trans (Nat.prod_primeFactors_dvd m)
        rw [Nat.Ioc_filter_dvd_card_eq_div] at hcard
        rw [le_div_iff₀ hpos]
        calc (((Icc 1 M).filter (fun m ↦ S ⊆ m.primeFactors)).card : ℝ) * ∏ p ∈ S, (p : ℝ)
            ≤ ((M / ∏ p ∈ S, p : ℕ) : ℝ) * ∏ p ∈ S, (p : ℝ) := by gcongr
          _ ≤ M := by
              rw [← Nat.cast_prod, ← Nat.cast_mul]
              exact_mod_cast Nat.div_mul_le_self M _
    _ = M * ∏ p ∈ T, (1 + a p / p) := by
        rw [prod_one_add, mul_sum]
        apply sum_congr rfl
        intro S _
        rw [prod_div_distrib]
        ring
    _ ≤ M * Real.exp (2 * (k * 3 ^ (k - 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc ∏ p ∈ T, (1 + a p / p) ≤ ∏ p ∈ T, Real.exp (a p / p) :=
              prod_le_prod₀ (fun p _ ↦ by have := ha0 p; positivity)
                (fun p _ ↦ by linarith [Real.add_one_le_exp (a p / p)])
          _ = Real.exp (∑ p ∈ T, a p / p) := (Real.exp_sum _ _).symm
          _ ≤ Real.exp (2 * (k * 3 ^ (k - 1))) := by
              apply Real.exp_le_exp.mpr
              have hbound : ∀ p ∈ T, a p / p ≤ (k * 3 ^ (k - 1)) * (1 / ((p : ℝ) - 1)) ^ 2 := by
                intro p hp
                have hp2 : 2 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
                have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
                have hu1 := one_le_u p
                have hu3 := u_le_three hp2
                have hpk := pow_sub_one_le (u p) hu1 k
                have h3k : u p ^ (k - 1) ≤ 3 ^ (k - 1) := pow_le_pow_left₀ (by linarith) hu3 _
                have hup : u p - 1 = p / ((p : ℝ) - 1) ^ 2 := by unfold u; ring
                have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                calc a p / p ≤ (k * u p ^ (k - 1) * (u p - 1)) / p := by
                      simp only [ha]; gcongr
                  _ ≤ (k * 3 ^ (k - 1) * (u p - 1)) / p := by
                      gcongr
                  _ = (k * 3 ^ (k - 1)) * (1 / ((p : ℝ) - 1)) ^ 2 := by
                      rw [hup]
                      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                      field_simp
              calc ∑ p ∈ T, a p / p ≤ ∑ p ∈ T, (k * 3 ^ (k - 1)) * (1 / ((p : ℝ) - 1)) ^ 2 :=
                    sum_le_sum hbound
                _ = (k * 3 ^ (k - 1)) * ∑ p ∈ T, (1 / ((p : ℝ) - 1)) ^ 2 := by rw [mul_sum]
                _ ≤ (k * 3 ^ (k - 1)) * 2 := by
                    apply mul_le_mul_of_nonneg_left _ (by positivity)
                    rcases Nat.lt_or_ge M 2 with hM | hM
                    · have : T = ∅ := by
                        rw [hT]; ext m; simp only [mem_filter, mem_Icc, Finset.notMem_empty,
                          iff_false]; omega
                      rw [this, sum_empty]; norm_num
                    calc ∑ p ∈ T, (1 / ((p : ℝ) - 1)) ^ 2 ≤ ∑ m ∈ Icc 2 M, (1 / ((m : ℝ) - 1)) ^ 2 :=
                          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                            (fun _ _ _ ↦ by positivity)
                      _ ≤ 2 - 1 / ((M : ℝ) - 1) := sum_Icc_two_inv_sq_le M hM
                      _ ≤ 2 := by
                          have : (2 : ℝ) ≤ M := by exact_mod_cast hM
                          have : 0 < 1 / ((M : ℝ) - 1) := by
                            have : (0 : ℝ) < (M : ℝ) - 1 := by linarith
                            positivity
                          linarith
                _ = 2 * (k * 3 ^ (k - 1)) := by ring
    _ = _ := by ring

/-- **Averaged singular factor.** For `b ≥ 2`,
`Σ_{1 ≤ i < b} F(6 i b (b - i))² ≤ U(6)² U(b)² · exp(216) · b`. -/
theorem sum_F_sq_le (b : ℕ) (hb : 2 ≤ b) :
    ∑ i ∈ Ico 1 b, F (6 * i * b * (b - i)) ^ 2 ≤
      U 6 ^ 2 * U b ^ 2 * (Real.exp (2 * (4 * 3 ^ (4 - 1))) * b) := by
  classical
  have hterm : ∀ i ∈ Ico 1 b, F (6 * i * b * (b - i)) ^ 2 ≤
      U 6 ^ 2 * U b ^ 2 * (U i ^ 2 * U (b - i) ^ 2) := by
    intro i hi
    simp only [mem_Ico] at hi
    have hi0 : i ≠ 0 := by omega
    have hbi : b - i ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hE : F (6 * i * b * (b - i)) ≤ U 6 * U i * U b * U (b - i) := by
      calc F (6 * i * b * (b - i)) ≤ U (6 * i * b * (b - i)) := F_le_U (by positivity)
        _ ≤ U (6 * i * b) * U (b - i) := U_mul_le (by positivity) hbi
        _ ≤ U (6 * i) * U b * U (b - i) :=
            mul_le_mul_of_nonneg_right (U_mul_le (by positivity) hb0) (U_nonneg _)
        _ ≤ U 6 * U i * U b * U (b - i) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (U_mul_le (by norm_num) hi0) (U_nonneg b)) (U_nonneg _)
    have hF0 : 0 ≤ F (6 * i * b * (b - i)) := sum_nonneg (fun _ _ ↦ by positivity)
    calc F (6 * i * b * (b - i)) ^ 2 ≤ (U 6 * U i * U b * U (b - i)) ^ 2 :=
          pow_le_pow_left₀ hF0 hE 2
      _ = U 6 ^ 2 * U b ^ 2 * (U i ^ 2 * U (b - i) ^ 2) := by ring
  -- AM–GM and the reflection `i ↦ b - i`.
  have hamgm : ∀ i ∈ Ico 1 b, U i ^ 2 * U (b - i) ^ 2 ≤ (U i ^ 4 + U (b - i) ^ 4) / 2 := by
    intro i _
    nlinarith [sq_nonneg (U i ^ 2 - U (b - i) ^ 2)]
  have hrefl : ∑ i ∈ Ico 1 b, U (b - i) ^ 4 = ∑ i ∈ Ico 1 b, U i ^ 4 := by
    apply sum_nbij' (fun i ↦ b - i) (fun i ↦ b - i)
    · intro i hi; rw [mem_Ico] at hi ⊢; omega
    · intro i hi; rw [mem_Ico] at hi ⊢; omega
    · intro i hi; rw [mem_Ico] at hi; omega
    · intro i hi; rw [mem_Ico] at hi; omega
    · intro i _; rfl
  have hIco : ∑ i ∈ Ico 1 b, U i ^ 4 ≤ ∑ m ∈ Icc 1 b, U m ^ 4 :=
    sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
      simp only [mem_Ico, mem_Icc] at hi ⊢; omega) (fun _ _ _ ↦ by positivity)
  have hmom := sum_U_pow_le b 4
  have hc : 0 ≤ U 6 ^ 2 * U b ^ 2 := by positivity
  calc ∑ i ∈ Ico 1 b, F (6 * i * b * (b - i)) ^ 2
      ≤ ∑ i ∈ Ico 1 b, U 6 ^ 2 * U b ^ 2 * (U i ^ 2 * U (b - i) ^ 2) := sum_le_sum hterm
    _ = U 6 ^ 2 * U b ^ 2 * ∑ i ∈ Ico 1 b, U i ^ 2 * U (b - i) ^ 2 := by rw [mul_sum]
    _ ≤ U 6 ^ 2 * U b ^ 2 * ∑ i ∈ Ico 1 b, (U i ^ 4 + U (b - i) ^ 4) / 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum hamgm) hc
    _ = U 6 ^ 2 * U b ^ 2 * ∑ i ∈ Ico 1 b, U i ^ 4 := by
        rw [← sum_div, sum_add_distrib, hrefl]; ring
    _ ≤ U 6 ^ 2 * U b ^ 2 * (Real.exp (2 * (4 * 3 ^ (4 - 1))) * b) := by
        apply mul_le_mul_of_nonneg_left _ hc
        push_cast at hmom
        exact hIco.trans hmom

end Erdos456Avg



-- ===== S3a/S3b/S3c

/-! Three-form sieve, part 1: roots of `x (a x + 1)(c x + 1)` modulo squarefree `d`. -/

namespace Erdos456Sieve3

open Finset

def zroots3 (a c d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter (fun x : ZMod d ↦ x * ((a : ZMod d) * x + 1) * ((c : ZMod d) * x + 1) = 0)

def rroots3 (a c d : ℕ) : Finset ℕ :=
  (range d).filter (fun r ↦ d ∣ r * (a * r + 1) * (c * r + 1))

lemma card_rroots3_eq (a c d : ℕ) [NeZero d] : (rroots3 a c d).card = (zroots3 a c d).card := by
  refine card_bij (fun (r : ℕ) _ ↦ ((r : ℕ) : ZMod d)) ?_ ?_ ?_
  · intro r hr
    simp only [rroots3, mem_filter, mem_range] at hr
    simp only [zroots3, mem_filter, mem_univ, true_and]
    have := (ZMod.natCast_eq_zero_iff (r * (a * r + 1) * (c * r + 1)) d).mpr hr.2
    push_cast at this
    exact this
  · intro r hr s hs h
    simp only [rroots3, mem_filter, mem_range] at hr hs
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hs.1] at h
    exact h
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [zroots3, mem_filter, mem_univ, true_and] at hx
    simp only [rroots3, mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx

lemma card_zroots3_mul (a c m n : ℕ) [NeZero m] [NeZero n] (h : Nat.Coprime m n) :
    have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    (zroots3 a c (m * n)).card = (zroots3 a c m).card * (zroots3 a c n).card := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [← card_product]
  let e := ZMod.chineseRemainder h
  apply card_bij (fun x _ ↦ e x)
  · intro x hx
    simp only [zroots3, mem_filter, mem_univ, true_and, mem_product] at hx ⊢
    have h1 := congrArg e hx
    rw [map_zero, map_mul, map_mul, map_add, map_add, map_mul, map_mul, map_one, map_natCast,
      map_natCast] at h1
    have hfst := congrArg Prod.fst h1
    have hsnd := congrArg Prod.snd h1
    simp only [Prod.fst_mul, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero,
      Prod.snd_mul, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero] at hfst hsnd
    exact ⟨hfst, hsnd⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    simp only [zroots3, mem_filter, mem_univ, true_and, mem_product] at hy ⊢
    apply e.injective
    rw [map_zero, map_mul, map_mul, map_add, map_add, map_mul, map_mul, map_one, map_natCast,
      map_natCast, RingEquiv.apply_symm_apply]
    ext
    · simp only [Prod.fst_mul, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero]
      exact hy.1
    · simp only [Prod.snd_mul, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero]
      exact hy.2

/-- At a prime with `p ∤ a`, `p ∤ c` and `a ≢ c`, there are exactly three roots: `0, -1/a, -1/c`. -/
lemma card_zroots3_prime (a c p : ℕ) [hp : Fact p.Prime] (ha : (a : ZMod p) ≠ 0)
    (hc : (c : ZMod p) ≠ 0) (hac : (a : ZMod p) ≠ (c : ZMod p)) :
    (zroots3 a c p).card = 3 := by
  have hz : zroots3 a c p = {0, -(a : ZMod p)⁻¹, -(c : ZMod p)⁻¹} := by
    ext x
    simp only [zroots3, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · left; exact h
      · right; left
        field_simp
        linear_combination h
      · right; right
        field_simp
        linear_combination h
    · rintro (h | h | h)
      · left; left; exact h
      · left; right
        rw [h]; field_simp; ring
      · right
        rw [h]; field_simp; ring
  rw [hz, card_insert_of_notMem, card_pair]
  · intro h
    apply hac
    exact inv_injective (neg_injective h)
  · simp only [mem_insert, mem_singleton, not_or]
    constructor
    · intro h
      exact inv_ne_zero ha (neg_eq_zero.mp h.symm)
    · intro h
      exact inv_ne_zero hc (neg_eq_zero.mp h.symm)

theorem card_rroots3_squarefree (a c : ℕ) :
    ∀ d : ℕ, Squarefree d →
      (∀ p, p.Prime → p ∣ d → ¬ p ∣ a ∧ ¬ p ∣ c ∧ ((a : ZMod p) ≠ (c : ZMod p))) →
      (rroots3 a c d).card = 3 ^ d.primeFactors.card := by
  intro d
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hsq hgood
    have hk1 : k = 1 := by
      by_contra hne
      have : p * p ∣ p ^ k := by
        rw [← pow_two]; exact pow_dvd_pow p (by omega)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
    subst hk1
    rw [pow_one] at hsq hgood ⊢
    have hpp : p.Prime := hp
    have : Fact p.Prime := ⟨hpp⟩
    obtain ⟨ha, hc, hac⟩ := hgood p hpp dvd_rfl
    rw [card_rroots3_eq, card_zroots3_prime a c p
      (by rwa [Ne, ZMod.natCast_eq_zero_iff]) (by rwa [Ne, ZMod.natCast_eq_zero_iff]) hac,
      hpp.primeFactors, card_singleton, pow_one]
  | zero =>
    intro hsq
    exact absurd hsq not_squarefree_zero
  | one =>
    intro _ _
    simp [rroots3]
  | coprime m n hm hn hmn ihm ihn =>
    intro hsq hgood
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero (m * n) := ⟨by positivity⟩
    have hsm : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_right m n)
    have hsn : Squarefree n := hsq.squarefree_of_dvd (dvd_mul_left n m)
    have hm' := ihm hsm (fun p hp hpm ↦ hgood p hp (hpm.trans (dvd_mul_right m n)))
    have hn' := ihn hsn (fun p hp hpn ↦ hgood p hp (hpn.trans (dvd_mul_left n m)))
    rw [card_rroots3_eq] at hm' hn' ⊢
    rw [card_zroots3_mul a c m n hmn, hm', hn', ← pow_add,
      Nat.Coprime.primeFactors_mul hmn, card_union_of_disjoint
        (Nat.Coprime.disjoint_primeFactors hmn)]

end Erdos456Sieve3


/-! Three-form sieve, part 2: a mixed coprime-splitting bound.
If `G l ≥ Σ_{d ∣ l} A(d) B(l/d)` on the divisors of a squarefree `P`, then
`Σ_{l ∣ P, l ≤ WA·WB} G l ≥ (1 - Σ_p α_p β_p)(Σ_{a ∣ P, a ≤ WA} A a)(Σ_{c ∣ P, c ≤ WB} B c)`,
where `α_p`, `β_p` bound the share of multiples of `p` in each sum. -/

namespace Erdos456Sieve3

open Finset

def divUpTo (P W : ℕ) : Finset ℕ := P.divisors.filter (· ≤ W)

theorem mixed_coprime_pairs_le (P WA WB : ℕ) (A B G : ℕ → ℝ)
    (hA : ∀ a, 0 ≤ A a) (hB : ∀ c, 0 ≤ B c)
    (hG : ∀ l ∈ P.divisors, ∑ d ∈ l.divisors, A d * B (l / d) ≤ G l) :
    ∑ x ∈ (divUpTo P WA ×ˢ divUpTo P WB).filter (fun x ↦ Nat.Coprime x.1 x.2), A x.1 * B x.2 ≤
      ∑ l ∈ P.divisors.filter (· ≤ WA * WB), G l := by
  classical
  set L := P.divisors.filter (· ≤ WA * WB) with hL
  have hR : ∑ x ∈ L.sigma (fun l ↦ l.divisors), A x.2 * B (x.1 / x.2) ≤ ∑ l ∈ L, G l := by
    rw [sum_sigma]
    apply sum_le_sum
    intro l hl
    exact hG l (mem_filter.mp hl).1
  refine le_trans ?_ hR
  let f : ℕ × ℕ → (Σ _ : ℕ, ℕ) := fun x ↦ ⟨x.1 * x.2, x.1⟩
  have hinj : Set.InjOn f ↑((divUpTo P WA ×ˢ divUpTo P WB).filter
      (fun x ↦ Nat.Coprime x.1 x.2)) := by
    intro x hx y hy hxy
    simp only [f, Sigma.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h2' : x.1 = y.1 := eq_of_heq h2
    simp only [coe_filter, mem_product, divUpTo, mem_filter, Nat.mem_divisors,
      Set.mem_setOf_eq] at hx hy
    have hx0 : x.1 ≠ 0 := fun h0 ↦ hx.1.1.1.2 (Nat.eq_zero_of_zero_dvd (h0 ▸ hx.1.1.1.1))
    apply Prod.ext h2'
    rw [h2'] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (h2' ▸ hx0)) h1
  calc ∑ x ∈ (divUpTo P WA ×ˢ divUpTo P WB).filter (fun x ↦ Nat.Coprime x.1 x.2), A x.1 * B x.2
      = ∑ y ∈ ((divUpTo P WA ×ˢ divUpTo P WB).filter (fun x ↦ Nat.Coprime x.1 x.2)).image f,
          A y.2 * B (y.1 / y.2) := by
        rw [sum_image hinj]
        apply sum_congr rfl
        intro x hx
        simp only [mem_filter, mem_product, divUpTo, Nat.mem_divisors] at hx
        have hx0 : 0 < x.1 := Nat.pos_of_ne_zero fun h0 ↦
          hx.1.1.1.2 (Nat.eq_zero_of_zero_dvd (h0 ▸ hx.1.1.1.1))
        simp only [f, Nat.mul_div_cancel_left _ hx0]
    _ ≤ ∑ x ∈ L.sigma (fun l ↦ l.divisors), A x.2 * B (x.1 / x.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          simp only [mem_filter, mem_product, divUpTo, Nat.mem_divisors] at hx
          obtain ⟨⟨⟨⟨ha, hP0⟩, haW⟩, ⟨⟨hc, _⟩, hcW⟩⟩, hcop⟩ := hx
          simp only [f, mem_sigma, hL, mem_filter, Nat.mem_divisors]
          refine ⟨⟨⟨hcop.mul_dvd_of_dvd_of_dvd ha hc, hP0⟩, Nat.mul_le_mul haW hcW⟩,
            dvd_mul_right _ _, ?_⟩
          intro h0
          rcases Nat.mul_eq_zero.mp h0 with h | h
          · rw [h] at ha; exact hP0 (Nat.eq_zero_of_zero_dvd ha)
          · rw [h] at hc; exact hP0 (Nat.eq_zero_of_zero_dvd hc)
        · intro y _ _
          exact mul_nonneg (hA _) (hB _)

theorem mixed_main_term_bound (P WA WB : ℕ) (A B G : ℕ → ℝ) (α β : ℕ → ℝ)
    (hA : ∀ a, 0 ≤ A a) (hB : ∀ c, 0 ≤ B c) (hα : ∀ p ∈ P.primeFactors, 0 ≤ α p)
    (hβ : ∀ p ∈ P.primeFactors, 0 ≤ β p)
    (hG : ∀ l ∈ P.divisors, ∑ d ∈ l.divisors, A d * B (l / d) ≤ G l)
    (hmA : ∀ p ∈ P.primeFactors,
      ∑ a ∈ (divUpTo P WA).filter (p ∣ ·), A a ≤ α p * ∑ a ∈ divUpTo P WA, A a)
    (hmB : ∀ p ∈ P.primeFactors,
      ∑ c ∈ (divUpTo P WB).filter (p ∣ ·), B c ≤ β p * ∑ c ∈ divUpTo P WB, B c) :
    (1 - ∑ p ∈ P.primeFactors, α p * β p) *
        ((∑ a ∈ divUpTo P WA, A a) * (∑ c ∈ divUpTo P WB, B c)) ≤
      ∑ l ∈ P.divisors.filter (· ≤ WA * WB), G l := by
  classical
  set DA := divUpTo P WA
  set DB := divUpTo P WB
  set SA := ∑ a ∈ DA, A a
  set SB := ∑ c ∈ DB, B c
  set F : ℕ × ℕ → ℝ := fun x ↦ A x.1 * B x.2 with hF
  have hFnn : ∀ x, 0 ≤ F x := fun x ↦ mul_nonneg (hA _) (hB _)
  have hsq : SA * SB = ∑ x ∈ DA ×ˢ DB, F x := by rw [sum_mul_sum, sum_product]
  have hsplit : ∑ x ∈ DA ×ˢ DB, F x =
      ∑ x ∈ (DA ×ˢ DB).filter (fun x ↦ Nat.Coprime x.1 x.2), F x +
        ∑ x ∈ (DA ×ˢ DB).filter (fun x ↦ ¬ Nat.Coprime x.1 x.2), F x :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have hnon : ∑ x ∈ (DA ×ˢ DB).filter (fun x ↦ ¬ Nat.Coprime x.1 x.2), F x ≤
      ∑ p ∈ P.primeFactors, α p * β p * (SA * SB) := by
    calc ∑ x ∈ (DA ×ˢ DB).filter (fun x ↦ ¬ Nat.Coprime x.1 x.2), F x
        ≤ ∑ x ∈ (DA ×ˢ DB).filter (fun x ↦ ¬ Nat.Coprime x.1 x.2),
            ∑ p ∈ P.primeFactors, (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0) := by
          apply sum_le_sum
          intro x hx
          simp only [mem_filter, mem_product, DA, divUpTo, Nat.mem_divisors] at hx
          obtain ⟨⟨⟨⟨ha, hP0⟩, _⟩, _⟩, hnc⟩ := hx
          obtain ⟨p, hp, hpa, hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
          have hpP : p ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa.trans ha, hP0⟩
          calc F x = (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0) := by rw [if_pos ⟨hpa, hpc⟩]
            _ ≤ _ := single_le_sum (f := fun q ↦ if q ∣ x.1 ∧ q ∣ x.2 then F x else 0)
                (fun q _ ↦ by split_ifs <;> simp [hFnn]) hpP
      _ ≤ ∑ x ∈ DA ×ˢ DB, ∑ p ∈ P.primeFactors, (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro x _ _
          exact sum_nonneg (fun q _ ↦ by split_ifs <;> simp [hFnn])
      _ = ∑ p ∈ P.primeFactors, ∑ x ∈ DA ×ˢ DB, (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0) :=
          sum_comm
      _ ≤ _ := by
          apply sum_le_sum
          intro p hpP
          have hmA' := hmA p hpP
          have hmB' := hmB p hpP
          have h0A : 0 ≤ ∑ a ∈ DA.filter (p ∣ ·), A a := sum_nonneg (fun _ _ ↦ hA _)
          have h0B : 0 ≤ ∑ c ∈ DB.filter (p ∣ ·), B c := sum_nonneg (fun _ _ ↦ hB _)
          calc ∑ x ∈ DA ×ˢ DB, (if p ∣ x.1 ∧ p ∣ x.2 then F x else 0)
              = ∑ x ∈ DA.filter (p ∣ ·) ×ˢ DB.filter (p ∣ ·), F x := by
                rw [← sum_filter]
                apply sum_congr _ (fun _ _ ↦ rfl)
                ext x
                simp only [mem_filter, mem_product]
                tauto
            _ = (∑ a ∈ DA.filter (p ∣ ·), A a) * (∑ c ∈ DB.filter (p ∣ ·), B c) := by
                rw [sum_mul_sum, sum_product]
            _ ≤ (α p * SA) * (β p * SB) := mul_le_mul hmA' hmB' h0B (by
                have := hα p hpP; have : 0 ≤ SA := sum_nonneg (fun _ _ ↦ hA _); positivity)
            _ = α p * β p * (SA * SB) := by ring
  have hcop := mixed_coprime_pairs_le P WA WB A B G hA hB hG
  rw [← sum_mul] at hnon
  rw [sub_mul, one_mul]
  linarith [hsq, hsplit, hnon, hcop]

end Erdos456Sieve3


/-! Three-form sieve, part 3: periodic count, the convolution identity, and a multiples bound. -/

namespace Erdos456Sieve3

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

def rroots3' (a c d : ℕ) : Finset ℕ :=
  (range d).filter (fun r ↦ d ∣ r * (a * r + 1) * (c * r + 1))

lemma dvd_iff_mod3 (a c d n : ℕ) :
    d ∣ n * (a * n + 1) * (c * n + 1) ↔ d ∣ (n % d) * (a * (n % d) + 1) * (c * (n % d) + 1) := by
  have h : n ≡ n % d [MOD d] := (Nat.mod_modEq n d).symm
  have hf : n * (a * n + 1) * (c * n + 1) ≡ (n % d) * (a * (n % d) + 1) * (c * (n % d) + 1) [MOD d] :=
    (h.mul ((h.mul_left a).add_right 1)).mul ((h.mul_left c).add_right 1)
  exact hf.dvd_iff dvd_rfl

theorem count_approx3 (a c d X : ℕ) (hd : 0 < d) :
    |((((range X).filter (fun n ↦ d ∣ n * (a * n + 1) * (c * n + 1))).card : ℕ) : ℝ) -
        (rroots3' a c d).card * X / d| ≤ (rroots3' a c d).card := by
  classical
  set R := rroots3' a c d with hR
  have hsplit : (range X).filter (fun n ↦ d ∣ n * (a * n + 1) * (c * n + 1)) =
      R.biUnion (fun r ↦ (range X).filter (fun n ↦ n % d = r)) := by
    ext n
    simp only [mem_filter, mem_biUnion, hR, rroots3', mem_range]
    constructor
    · rintro ⟨hn, hdv⟩
      exact ⟨n % d, ⟨Nat.mod_lt n hd, (dvd_iff_mod3 a c d n).mp hdv⟩, hn, rfl⟩
    · rintro ⟨r, ⟨_, hdv⟩, hn, rfl⟩
      exact ⟨hn, (dvd_iff_mod3 a c d n).mpr hdv⟩
  have hdisj : (↑R : Set ℕ).PairwiseDisjoint (fun r ↦ (range X).filter (fun n ↦ n % d = r)) := by
    intro r _ s _ hrs
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [mem_filter] at hn hn'
    exact hrs (hn.2.symm.trans hn'.2)
  have hclass : ∀ r ∈ R, ((range X).filter (fun n ↦ n % d = r)).card = X / d +
      (if r % d < X % d then 1 else 0) := by
    intro r hr
    have hrd : r < d := by simp only [hR, rroots3', mem_filter, mem_range] at hr; exact hr.1
    rw [← Nat.count_modEq_card (b := X) (hr := hd) r, Nat.count_eq_card_filter_range]
    congr 1
    ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hrd]
  rw [hsplit, card_biUnion hdisj, sum_congr rfl hclass, sum_add_distrib, sum_const, smul_eq_mul]
  have hX : (X : ℝ) / d - (X / d : ℕ) ∈ Set.Ico (0 : ℝ) 1 := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    constructor
    · rw [sub_nonneg, le_div_iff₀ hdR]
      exact_mod_cast Nat.div_mul_le_self X d
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
      have h' : (X : ℝ) < ((X / d : ℕ) : ℝ) * d + d := by
        exact_mod_cast Nat.lt_div_mul_add (a := X) hd
      rw [add_mul, one_mul]
      linarith
  have ht : (∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) ≤ R.card := by
    calc (∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) ≤ ∑ _r ∈ R, 1 :=
          sum_le_sum (fun r _ ↦ by split_ifs <;> omega)
      _ = R.card := by simp
  push_cast
  have ht' : ((∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) : ℝ) ≤ R.card := by
    exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ ((∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) : ℝ) := by positivity
  push_cast at ht' ht0
  obtain ⟨h0, h1⟩ := hX
  have hRc : (0 : ℝ) ≤ R.card := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.le hRc, mul_nonneg hRc h0,
    show (R.card : ℝ) * X / d = R.card * ((X : ℝ) / d) by ring]

lemma totient_mul_div_of_squarefree {l a : ℕ} (hl : Squarefree l) (ha : a ∣ l) :
    a.totient * (l / a).totient = l.totient := by
  have hcop : Nat.Coprime a (l / a) :=
    Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' ha]; exact hl)
  rw [← Nat.totient_mul hcop, Nat.mul_div_cancel' ha]

lemma card_divisors_sq {l : ℕ} (hl : Squarefree l) :
    l.divisors.card = 2 ^ l.primeFactors.card := by
  rw [Nat.card_divisors hl.ne_zero, ← prod_const]
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hl (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

/-- `Σ_{d ∣ l} τ(d) = 3^{ω(l)}` for squarefree `l`. -/
lemma sum_card_divisors_sq {l : ℕ} (hl : Squarefree l) :
    ∑ d ∈ l.divisors, (d.divisors.card : ℝ) = 3 ^ l.primeFactors.card := by
  have hmul : ((σ 0 : ArithmeticFunction ℕ) * ζ).IsMultiplicative :=
    isMultiplicative_sigma.mul isMultiplicative_zeta
  have happly : ∀ n, ((σ 0 : ArithmeticFunction ℕ) * ζ) n = ∑ d ∈ n.divisors, d.divisors.card := by
    intro n
    rw [mul_zeta_apply]
    simp [sigma_zero_apply]
  have h := hmul.multiplicative_factorization ((σ 0 : ArithmeticFunction ℕ) * ζ) hl.ne_zero
  rw [happly, Nat.prod_factorization_eq_prod_primeFactors] at h
  have h3 : ∀ p ∈ l.primeFactors, ((σ 0 : ArithmeticFunction ℕ) * ζ) (p ^ l.factorization p) = 3 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hl hpp (Nat.dvd_of_mem_primeFactors hp), pow_one,
      happly, hpp.divisors, sum_pair hpp.one_lt.ne, Nat.divisors_one, hpp.divisors, card_singleton,
      card_pair hpp.one_lt.ne]
  rw [prod_congr rfl h3, prod_const] at h
  exact_mod_cast h

/-- The convolution `Σ_{d ∣ l} (τ(d)/φ(d)) (1/φ(l/d)) = 3^{ω(l)}/φ(l)` for squarefree `l`. -/
lemma conv_eq {l : ℕ} (hl : Squarefree l) :
    ∑ d ∈ l.divisors, ((d.divisors.card : ℝ) / d.totient) * (1 / ((l / d).totient : ℝ)) =
      3 ^ l.primeFactors.card / l.totient := by
  rw [← sum_card_divisors_sq hl, sum_div]
  apply sum_congr rfl
  intro d hd
  have ht := totient_mul_div_of_squarefree hl (Nat.dvd_of_mem_divisors hd)
  rw [← ht, Nat.cast_mul]
  field_simp

/-- Multiples of `p` among small divisors cost a factor `2/(p-1)` in the weighted sum of `τ/φ`. -/
lemma sum_multiples_tau_le (P W p : ℕ) (hP : Squarefree P) (hp : p.Prime) :
    ∑ a ∈ (P.divisors.filter (· ≤ W)).filter (p ∣ ·), (a.divisors.card : ℝ) / a.totient ≤
      (2 / ((p : ℝ) - 1)) * ∑ a ∈ P.divisors.filter (· ≤ W), (a.divisors.card : ℝ) / a.totient := by
  classical
  rw [mul_sum]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hinj : Set.InjOn (fun a ↦ a / p) ↑((P.divisors.filter (· ≤ W)).filter (p ∣ ·)) := by
    intro a ha b hb hab
    simp only [coe_filter, Set.mem_setOf_eq] at ha hb
    simp only at hab
    rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
  calc ∑ a ∈ (P.divisors.filter (· ≤ W)).filter (p ∣ ·), (a.divisors.card : ℝ) / a.totient
      = ∑ a ∈ (P.divisors.filter (· ≤ W)).filter (p ∣ ·),
          2 / ((p : ℝ) - 1) * ((a / p).divisors.card / (a / p).totient) := by
        apply sum_congr rfl
        intro a ha
        simp only [mem_filter, Nat.mem_divisors] at ha
        obtain ⟨⟨⟨haP, hP0⟩, _⟩, hpa⟩ := ha
        have hsq : Squarefree a := hP.squarefree_of_dvd haP
        have hcop : Nat.Coprime p (a / p) :=
          Nat.coprime_of_squarefree_mul (by rw [Nat.mul_div_cancel' hpa]; exact hsq)
        have ht := totient_mul_div_of_squarefree hsq hpa
        rw [Nat.totient_prime hp] at ht
        have hτ : a.divisors.card = 2 * (a / p).divisors.card := by
          conv_lhs => rw [← Nat.mul_div_cancel' hpa]
          rw [Nat.Coprime.card_divisors_mul hcop, hp.divisors, card_pair hp.one_lt.ne]
        rw [hτ, ← ht, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one]
        push_cast
        exact mul_div_mul_comm _ _ _ _
    _ = ∑ b ∈ ((P.divisors.filter (· ≤ W)).filter (p ∣ ·)).image (fun a ↦ a / p),
          2 / ((p : ℝ) - 1) * ((b.divisors.card : ℝ) / b.totient) := by
        rw [sum_image hinj]
    _ ≤ ∑ b ∈ P.divisors.filter (· ≤ W), 2 / ((p : ℝ) - 1) * ((b.divisors.card : ℝ) / b.totient) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro b hb
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
          simp only [mem_filter, Nat.mem_divisors] at ha ⊢
          obtain ⟨⟨⟨haP, hP0⟩, haW⟩, hpa⟩ := ha
          exact ⟨⟨(Nat.div_dvd_of_dvd hpa).trans haP, hP0⟩, (Nat.div_le_self a p).trans haW⟩
        · intro b _ _
          have : (0 : ℝ) < p - 1 := by linarith
          positivity

end Erdos456Sieve3



-- ===== S2x

/-! The sieve for `x (c x + 1)`: roots modulo squarefree `d`, and the periodic count. -/

namespace Erdos456SieveX

open Finset

def zrootsX (c d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter (fun x : ZMod d ↦ x * ((c : ZMod d) * x + 1) = 0)

def rrootsX (c d : ℕ) : Finset ℕ :=
  (range d).filter (fun r ↦ d ∣ r * (c * r + 1))

lemma card_rrootsX_eq (c d : ℕ) [NeZero d] : (rrootsX c d).card = (zrootsX c d).card := by
  refine card_bij (fun (r : ℕ) _ ↦ ((r : ℕ) : ZMod d)) ?_ ?_ ?_
  · intro r hr
    simp only [rrootsX, mem_filter, mem_range] at hr
    simp only [zrootsX, mem_filter, mem_univ, true_and]
    have := (ZMod.natCast_eq_zero_iff (r * (c * r + 1)) d).mpr hr.2
    push_cast at this
    exact this
  · intro r hr s hs h
    simp only [rrootsX, mem_filter, mem_range] at hr hs
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hs.1] at h
    exact h
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [zrootsX, mem_filter, mem_univ, true_and] at hx
    simp only [rrootsX, mem_filter, mem_range]
    refine ⟨ZMod.val_lt x, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hx

lemma card_zrootsX_mul (c m n : ℕ) [NeZero m] [NeZero n] (h : Nat.Coprime m n) :
    have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    (zrootsX c (m * n)).card = (zrootsX c m).card * (zrootsX c n).card := by
  have : NeZero (m * n) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  rw [← card_product]
  let e := ZMod.chineseRemainder h
  apply card_bij (fun x _ ↦ e x)
  · intro x hx
    simp only [zrootsX, mem_filter, mem_univ, true_and, mem_product] at hx ⊢
    have h1 := congrArg e hx
    rw [map_zero, map_mul, map_add, map_mul, map_one, map_natCast] at h1
    have hfst := congrArg Prod.fst h1
    have hsnd := congrArg Prod.snd h1
    simp only [Prod.fst_mul, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero,
      Prod.snd_mul, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero] at hfst hsnd
    exact ⟨hfst, hsnd⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    simp only [zrootsX, mem_filter, mem_univ, true_and, mem_product] at hy ⊢
    apply e.injective
    rw [map_zero, map_mul, map_add, map_mul, map_one, map_natCast, RingEquiv.apply_symm_apply]
    ext
    · simp only [Prod.fst_mul, Prod.fst_add, Prod.fst_natCast, Prod.fst_one, Prod.fst_zero]
      exact hy.1
    · simp only [Prod.snd_mul, Prod.snd_add, Prod.snd_natCast, Prod.snd_one, Prod.snd_zero]
      exact hy.2

/-- At a prime with `p ∤ c`, there are exactly two roots: `0, -1/c`. -/
lemma card_zrootsX_prime (c p : ℕ) [hp : Fact p.Prime] (hc : (c : ZMod p) ≠ 0) :
    (zrootsX c p).card = 2 := by
  have hz : zrootsX c p = {0, -(c : ZMod p)⁻¹} := by
    ext x
    simp only [zrootsX, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero]
    constructor
    · rintro (h | h)
      · left; exact h
      · right; field_simp; linear_combination h
    · rintro (h | h)
      · left; exact h
      · right; rw [h]; field_simp; ring
  rw [hz, card_pair]
  intro h
  exact inv_ne_zero hc (neg_eq_zero.mp h.symm)

theorem card_rrootsX_squarefree (c : ℕ) :
    ∀ d : ℕ, Squarefree d → (∀ p, p.Prime → p ∣ d → ¬ p ∣ c) →
      (rrootsX c d).card = 2 ^ d.primeFactors.card := by
  intro d
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hsq hgood
    have hk1 : k = 1 := by
      by_contra hne
      have : p * p ∣ p ^ k := by
        rw [← pow_two]; exact pow_dvd_pow p (by omega)
      exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
    subst hk1
    rw [pow_one] at hsq hgood ⊢
    have hpp : p.Prime := hp
    have : Fact p.Prime := ⟨hpp⟩
    have hc := hgood p hpp dvd_rfl
    rw [card_rrootsX_eq, card_zrootsX_prime c p (by rwa [Ne, ZMod.natCast_eq_zero_iff]),
      hpp.primeFactors, card_singleton, pow_one]
  | zero =>
    intro hsq
    exact absurd hsq not_squarefree_zero
  | one =>
    intro _ _
    simp [rrootsX]
  | coprime m n hm hn hmn ihm ihn =>
    intro hsq hgood
    have : NeZero m := ⟨by omega⟩
    have : NeZero n := ⟨by omega⟩
    have : NeZero (m * n) := ⟨by positivity⟩
    have hsm : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_right m n)
    have hsn : Squarefree n := hsq.squarefree_of_dvd (dvd_mul_left n m)
    have hm' := ihm hsm (fun p hp hpm ↦ hgood p hp (hpm.trans (dvd_mul_right m n)))
    have hn' := ihn hsn (fun p hp hpn ↦ hgood p hp (hpn.trans (dvd_mul_left n m)))
    rw [card_rrootsX_eq] at hm' hn' ⊢
    rw [card_zrootsX_mul c m n hmn, hm', hn', ← pow_add,
      Nat.Coprime.primeFactors_mul hmn, card_union_of_disjoint
        (Nat.Coprime.disjoint_primeFactors hmn)]



lemma dvd_iff_modX (c d n : ℕ) :
    d ∣ n * (c * n + 1) ↔ d ∣ (n % d) * (c * (n % d) + 1) := by
  have h : n ≡ n % d [MOD d] := (Nat.mod_modEq n d).symm
  have hf : n * (c * n + 1) ≡ (n % d) * (c * (n % d) + 1) [MOD d] :=
    h.mul ((h.mul_left c).add_right 1)
  exact hf.dvd_iff dvd_rfl

theorem count_approxX (c d X : ℕ) (hd : 0 < d) :
    |((((range X).filter (fun n ↦ d ∣ n * (c * n + 1))).card : ℕ) : ℝ) -
        (rrootsX c d).card * X / d| ≤ (rrootsX c d).card := by
  classical
  set R := rrootsX c d with hR
  have hsplit : (range X).filter (fun n ↦ d ∣ n * (c * n + 1)) =
      R.biUnion (fun r ↦ (range X).filter (fun n ↦ n % d = r)) := by
    ext n
    simp only [mem_filter, mem_biUnion, hR, rrootsX, mem_range]
    constructor
    · rintro ⟨hn, hdv⟩
      exact ⟨n % d, ⟨Nat.mod_lt n hd, (dvd_iff_modX c d n).mp hdv⟩, hn, rfl⟩
    · rintro ⟨r, ⟨_, hdv⟩, hn, rfl⟩
      exact ⟨hn, (dvd_iff_modX c d n).mpr hdv⟩
  have hdisj : (↑R : Set ℕ).PairwiseDisjoint (fun r ↦ (range X).filter (fun n ↦ n % d = r)) := by
    intro r _ s _ hrs
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn hn'
    simp only [mem_filter] at hn hn'
    exact hrs (hn.2.symm.trans hn'.2)
  have hclass : ∀ r ∈ R, ((range X).filter (fun n ↦ n % d = r)).card = X / d +
      (if r % d < X % d then 1 else 0) := by
    intro r hr
    have hrd : r < d := by simp only [hR, rrootsX, mem_filter, mem_range] at hr; exact hr.1
    rw [← Nat.count_modEq_card (b := X) (hr := hd) r, Nat.count_eq_card_filter_range]
    congr 1
    ext n
    simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hrd]
  rw [hsplit, card_biUnion hdisj, sum_congr rfl hclass, sum_add_distrib, sum_const, smul_eq_mul]
  have hX : (X : ℝ) / d - (X / d : ℕ) ∈ Set.Ico (0 : ℝ) 1 := by
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    constructor
    · rw [sub_nonneg, le_div_iff₀ hdR]
      exact_mod_cast Nat.div_mul_le_self X d
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdR]
      have h' : (X : ℝ) < ((X / d : ℕ) : ℝ) * d + d := by
        exact_mod_cast Nat.lt_div_mul_add (a := X) hd
      rw [add_mul, one_mul]
      linarith
  have ht : (∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) ≤ R.card := by
    calc (∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) ≤ ∑ _r ∈ R, 1 :=
          sum_le_sum (fun r _ ↦ by split_ifs <;> omega)
      _ = R.card := by simp
  push_cast
  have ht' : ((∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) : ℝ) ≤ R.card := by
    exact_mod_cast ht
  have ht0 : (0 : ℝ) ≤ ((∑ r ∈ R, (if r % d < X % d then 1 else 0) : ℕ) : ℝ) := by positivity
  push_cast at ht' ht0
  obtain ⟨h0, h1⟩ := hX
  have hRc : (0 : ℝ) ≤ R.card := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.le hRc, mul_nonneg hRc h0,
    show (R.card : ℝ) * X / d = R.card * ((X : ℝ) / d) by ring]


end Erdos456SieveX





-- ===== ported PrimeNumberTheoremAnd sieve


-- ===== AuxResults
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/


noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset


namespace ArithmeticFunction.IsMultiplicative

variable {R : Type*}

theorem prod_factors_of_mult (f : ArithmeticFunction ℝ)
    (h_mult : ArithmeticFunction.IsMultiplicative f) {l : ℕ} (hl : Squarefree l) :
    ∏ a ∈ l.primeFactors, f a = f l := by
  rw [←IsMultiplicative.map_prod_of_subset_primeFactors h_mult l _ Finset.Subset.rfl,
    Nat.prod_primeFactors_of_squarefree hl]

end ArithmeticFunction.IsMultiplicative

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem ite_sum_zero {p : Prop} [Decidable p] (s : Finset ℕ) (f : ℕ → ℝ) :
    (if p then (∑ x ∈ s, f x) else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

theorem conv_lambda_sq_larger_sum (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ n.divisors,
        ∑ d1 ∈ d.divisors,
          ∑ d2 ∈ d.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0) =
      ∑ d ∈ n.divisors,
        ∑ d1 ∈ n.divisors,
          ∑ d2 ∈ n.divisors, if d = Nat.lcm d1 d2 then f d1 d2 d else 0 := by
  apply sum_congr rfl; intro d hd
  rw [mem_divisors] at hd
  simp_rw [←Nat.divisors_filter_dvd_of_dvd hd.2 hd.1, sum_filter, ←ite_and, ite_sum_zero,
    ←ite_and]
  congr with d1
  congr with d2
  congr
  rw [eq_iff_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h, ?_⟩
  rintro rfl
  exact ⟨Nat.dvd_lcm_left d1 d2, Nat.dvd_lcm_right d1 d2, rfl⟩

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]--
  by_cases hl : l ∣ m
  · rw [ite_eq_left hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [ite_eq_left rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [ite_eq_right hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [ite_eq_right hl, sum_eq_zero]; intro d hd
    rw [ite_eq_right, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)


theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem multiplicative_zero_of_zero_dvd (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    {m n : ℕ} (h_sq : Squarefree n) (hmn : m ∣ n) (h_zero : f m = 0) : f n = 0 := by
  rcases hmn with ⟨k, rfl⟩
  simp only [MulZeroClass.zero_mul,
    h_mult.map_mul_of_coprime (coprime_of_squarefree_mul h_sq), h_zero]

theorem div_mult_of_dvd_squarefree (f : ArithmeticFunction ℝ) (h_mult : IsMultiplicative f)
    (l d : ℕ) (hdl : d ∣ l) (hl : Squarefree l) (hd : f d ≠ 0) : f l / f d = f (l / d) := by
  apply div_eq_of_eq_mul hd
  rw [← h_mult.right, Nat.div_mul_cancel hdl]
  apply coprime_of_squarefree_mul
  convert hl
  exact Nat.div_mul_cancel hdl

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

-- Lemma 3.1 in Heath-Brown's notes
theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_ -- do we need this one?
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, ite_eq_left hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ ite_eq_right fun h => hd_ne.symm h.1
    · exact fun h ↦ ite_eq_right fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [ite_eq_left h]
    rw [ite_eq_right h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [ite_eq_left]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP


end Aux

-- ===== Basic
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/


noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)
local notation3 "ν" => BoundingSieve.nu (self := s)
local notation3 "P" => BoundingSieve.prodPrimes (self := s)
local notation3 "a" => BoundingSieve.weights (self := s)
local notation3 "X" => BoundingSieve.totalMass (self := s)
local notation3 "A" => BoundingSieve.support (self := s)
local notation3 "𝒜" => BoundingSieve.multSum (s := s)
local notation3 "R" => BoundingSieve.rem (s := s)

-- S = ∑_{l|P, l≤√y} g(l)
-- Used in statement of the simple form of the selberg bound
def selbergTerms : ArithmeticFunction ℝ :=
  s.nu.pmul (.prodPrimeFactors fun p =>  1 / (1 - ν p))

local notation3 "g" => SelbergSieve.selbergTerms s

theorem selbergTerms_apply (d : ℕ) :
    g d = ν d * ∏ p ∈ d.primeFactors, 1/(1 - ν p) := by
  unfold selbergTerms
  by_cases h : d=0
  · rw [h]; simp
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.prodPrimeFactors_apply h]

section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

def IsLowerMoebius (μMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, ∑ d ∈ n.divisors, μMinus d ≤ (if n=1 then 1 else 0)

structure LowerBoundSieve where mk ::
  μMinus : ℕ → ℝ
  hμMinus : IsLowerMoebius μMinus

instance lbToμMinus : CoeFun LowerBoundSieve fun _ => ℕ → ℝ where coe lb := lb.μMinus

end UpperBoundSieve

section SieveLemmas

theorem nu_ne_zero_of_mem_divisors_prodPrimes {d : ℕ} (hd : d ∈ divisors P) : ν d ≠ 0 := by
  apply _root_.ne_of_gt
  rw [mem_divisors] at hd
  apply nu_pos_of_dvd_prodPrimes hd.left

def delta (n : ℕ) : ℝ := if n=1 then 1 else 0

local notation "δ" => delta

theorem siftedSum_as_delta : siftedSum (s := s) = ∑ d ∈ s.support, a d * δ (Nat.gcd P d) :=
  by
  rw [siftedSum_eq_sum_support_mul_ite]
  simp only [delta]

-- Unused ?
theorem nu_lt_self_of_dvd_prodPrimes (d : ℕ) (hdP : d ∣ P) (hd_ne_one : d ≠ 1) : ν d < 1 :=
  nu_lt_one_of_dvd_prodPrimes hdP hd_ne_one

-- Facts about g
@[aesop safe]
theorem selbergTerms_pos (l : ℕ) (hl : l ∣ P) : 0 < g l := by
  rw [selbergTerms_apply]
  apply mul_pos
  · exact nu_pos_of_dvd_prodPrimes hl
  apply prod_pos
  intro p hp
  rw [one_div_pos]
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ P := (Nat.dvd_of_mem_primeFactors hp).trans hl
  linarith only [s.nu_lt_one_of_prime p hp_prime hp_dvd]

theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative g := by
  unfold selbergTerms
  arith_mult

theorem one_div_selbergTerms_eq_conv_moebius_nu (l : ℕ) (hl : Squarefree l)
    (hnu_nonzero : ν l ≠ 0) : 1 / g l = ∑ d ∈ l.divisors, (μ <| l / d) * (ν d)⁻¹ :=
  by
  rw [selbergTerms_apply]
  simp only [one_div, prod_inv_distrib, mul_inv, inv_inv]
  rw [(s.nu_mult).prodPrimeFactors_one_sub_of_squarefree _ hl]
  rw [mul_sum]
  apply symm
  rw [← Nat.sum_divisorsAntidiagonal' fun d e : ℕ => ↑(μ d) * (ν e)⁻¹]
  rw [Nat.sum_divisorsAntidiagonal fun d e : ℕ => ↑(μ d) * (ν e)⁻¹]
  apply sum_congr rfl; intro d hd
  have hd_dvd : d ∣ l := dvd_of_mem_divisors hd
  rw [←div_mult_of_dvd_squarefree ν s.nu_mult l d (dvd_of_mem_divisors hd) hl, inv_div]
  · ring
  revert hnu_nonzero; contrapose
  exact multiplicative_zero_of_zero_dvd ν s.nu_mult hl hd_dvd

theorem nu_eq_conv_one_div_selbergTerms (d : ℕ) (hdP : d ∣ P) :
    (ν d)⁻¹ = ∑ l ∈ divisors P, if l ∣ d then 1 / g l else 0 := by
  apply symm
  rw [←sum_filter, Nat.divisors_filter_dvd_of_dvd prodPrimes_ne_zero hdP]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero <| ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
  revert hdP; revert d
  apply (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on {n | n ∣ P} (fun _ _ => Nat.dvd_trans)).mpr
  intro l _ hlP
  rw [sum_divisorsAntidiagonal' (f:=fun x y => (μ <| x) * (ν y)⁻¹) (n:=l)]
  apply symm
  exact one_div_selbergTerms_eq_conv_moebius_nu _ l
    (Squarefree.squarefree_of_dvd hlP s.prodPrimes_squarefree)
    (_root_.ne_of_gt <| nu_pos_of_dvd_prodPrimes hlP)

theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ P) :
    (∑ l ∈ divisors P, if l ∣ d then g l else 0) = g d * (ν d)⁻¹ := by
  calc
    (∑ l ∈ divisors P, if l ∣ d then g l else 0) =
        ∑ l ∈ divisors P, if l ∣ d then g (d / l) else 0 := by
      rw [← sum_over_dvd_ite prodPrimes_ne_zero hd,
        ← Nat.sum_divisorsAntidiagonal fun x _ => g x,
        Nat.sum_divisorsAntidiagonal' fun x _ => g x, sum_over_dvd_ite prodPrimes_ne_zero hd]
    _ = g d * ∑ l ∈ divisors P, if l ∣ d then 1 / g l else 0 := by
      rw [mul_sum]; apply sum_congr rfl; intro l hl
      rw [mul_ite_zero]; apply if_ctx_congr Iff.rfl _ (fun _ => rfl); intro h
      rw [← div_mult_of_dvd_squarefree g (selbergTerms_mult s) d l h]
      · ring
      · apply Squarefree.squarefree_of_dvd hd s.prodPrimes_squarefree
      · apply _root_.ne_of_gt; rw [mem_divisors] at hl; apply selbergTerms_pos; exact hl.left
    _ = g d * (ν d)⁻¹ := by rw [← nu_eq_conv_one_div_selbergTerms s d hd]

theorem upper_bound_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ ∑ d ∈ divisors P, μPlus d * multSum (s := s) d :=
  siftedSum_le_sum_of_upperMoebius _ μPlus.hμPlus

theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ X * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

-- Results about Lambda Squared Sieves
section LambdaSquared

def lambdaSquared (weights : ℕ → ℝ) : ℕ → ℝ := fun d =>
  ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
    if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem upperMoebius_of_lambda_sq (weights : ℕ → ℝ) (hw : weights 1 = 1) :
    IsUpperMoebius <| lambdaSquared weights := by
  dsimp [IsUpperMoebius, lambdaSquared]
  intro n
  have h_sq :
    (∑ d ∈ n.divisors, ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
      if d = Nat.lcm d1 d2 then weights d1 * weights d2 else 0) =
      (∑ d ∈ n.divisors, weights d) ^ 2 := by
    rw [sq, mul_sum, conv_lambda_sq_larger_sum _ n, sum_comm]
    apply sum_congr rfl; intro d1 hd1
    rw [sum_mul, sum_comm]
    apply sum_congr rfl; intro d2 hd2
    rw [sum_ite_eq_of_mem']
    · ring
    rw [mem_divisors, Nat.lcm_dvd_iff]
    exact ⟨⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩, (mem_divisors.mp hd1).2⟩
  rw [h_sq]
  split_ifs with hn
  · rw [hn]; simp [hw]
  · apply sq_nonneg

-- set_option quotPrecheck false
-- variable (s : Sieve)

-- local notation3 "ν" => Sieve.nu s
-- local notation3 "P" => Sieve.prodPrimes s
-- local notation3 "a" => Sieve.weights s
-- local notation3 "X" => Sieve.totalMass s
-- local notation3 "R" => Sieve.rem s
-- local notation3 "g" => Sieve.selbergTerms s

theorem lambdaSquared_mainSum_eq_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ d1 ∈ divisors P, ∑ d2 ∈ divisors P,
        ν d1 * w d1 * ν d2 * w d2 * (ν (d1.gcd d2))⁻¹ := by
  dsimp only [mainSum, lambdaSquared]
  trans (∑ d ∈ divisors P, ∑ d1 ∈ divisors d, ∑ d2 ∈ divisors d,
          if d = d1.lcm d2 then w d1 * w d2 * ν d else 0)
  · rw [sum_congr rfl]; intro d _
    rw [sum_mul, sum_congr rfl]; intro d1 _
    rw [sum_mul, sum_congr rfl]; intro d2 _
    rw [ite_zero_mul]

  trans (∑ d ∈ divisors P, ∑ d1 ∈ divisors P, ∑ d2 ∈ divisors P,
          if d = d1.lcm d2 then w d1 * w d2 * ν d else 0)
  · apply conv_lambda_sq_larger_sum
  rw [sum_comm, sum_congr rfl]; intro d1 hd1
  rw [sum_comm, sum_congr rfl]; intro d2 hd2
  have h : d1.lcm d2 ∣ P :=
    Nat.lcm_dvd_iff.mpr ⟨dvd_of_mem_divisors hd1, dvd_of_mem_divisors hd2⟩
  rw [sum_ite_eq_of_mem' (divisors P) (d1.lcm d2) _ (mem_divisors.mpr ⟨h, prodPrimes_ne_zero⟩)]
  rw [s.nu_mult.map_lcm]
  · ring
  refine _root_.ne_of_gt (nu_pos_of_dvd_prodPrimes ?_)
  trans d1
  · exact Nat.gcd_dvd_left d1 d2
  · exact dvd_of_mem_divisors hd1

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors P,
        1 / g l * (∑ d ∈ divisors P, if l ∣ d then ν d * w d else 0) ^ 2 :=
  by
  rw [lambdaSquared_mainSum_eq_quad_form s w]
  trans (∑ d1 ∈ divisors P, ∑ d2 ∈ divisors P, (∑ l ∈ divisors P,
          if l ∣ d1.gcd d2 then 1 / g l * (ν d1 * w d1) * (ν d2 * w d2) else 0))
  · apply sum_congr rfl; intro d1 hd1; apply sum_congr rfl; intro d2 _
    have hgcd_dvd: d1.gcd d2 ∣ P := Trans.trans (Nat.gcd_dvd_left d1 d2) (dvd_of_mem_divisors hd1)
    rw [nu_eq_conv_one_div_selbergTerms s _ hgcd_dvd, mul_sum]
    apply sum_congr rfl; intro l _
    rw [mul_ite_zero]; apply if_congr Iff.rfl _ rfl
    ring
  trans (∑ l ∈ divisors P, ∑ d1 ∈ divisors P, ∑ d2 ∈ divisors P,
        if l ∣ Nat.gcd d1 d2 then 1 / selbergTerms s l * (ν d1 * w d1) * (ν d2 * w d2) else 0)
  · apply symm; rw [sum_comm, sum_congr rfl]; intro d1 _
    rw [sum_comm]
  apply sum_congr rfl; intro l _
  rw [sq, sum_mul, mul_sum, sum_congr rfl]; intro d1 _
  rw [mul_sum, mul_sum, sum_congr rfl]; intro d2 _
  rw [ite_zero_mul_ite_zero, mul_ite_zero]
  apply if_congr (Nat.dvd_gcd_iff) _ rfl;
  ring

end LambdaSquared

end SelbergSieve

-- ===== Selberg
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/


/-!
# The Selberg Sieve

This file proves `selberg_bound_simple`, the main theorem of the Selberg.
-/

set_option lang.lemmaCmd true

noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve
set_option quotPrecheck false

variable (s : SelbergSieve)
local notation3 "ν" => BoundingSieve.nu (self := SelbergSieve.toBoundingSieve (self := s))
local notation3 "P" => BoundingSieve.prodPrimes (self := SelbergSieve.toBoundingSieve (self := s))
local notation3 "a" => BoundingSieve.weights (self := SelbergSieve.toBoundingSieve (self := s))
local notation3 "X" => BoundingSieve.totalMass (self := SelbergSieve.toBoundingSieve (self := s))
local notation3 "A" => BoundingSieve.support (self := SelbergSieve.toBoundingSieve (self := s))
local notation3 "𝒜" => BoundingSieve.multSum (s := SelbergSieve.toBoundingSieve (self := s))
local notation3 "R" => BoundingSieve.rem (s := SelbergSieve.toBoundingSieve (self := s))
local notation3 "g" => SelbergSieve.selbergTerms (SelbergSieve.toBoundingSieve (self := s))
local notation3 "y" => SelbergSieve.level (self := s)
local notation3 "hy" => SelbergSieve.one_le_level (self := s)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors P, if l ^ 2 ≤ y then g l else 0

set_option quotPrecheck false
local notation3 "S" => SelbergSieve.selbergBoundingSum s

theorem selbergBoundingSum_pos :
    0 < S := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : S ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ S := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ P then
    (ν d)⁻¹ * g d * μ d * S⁻¹ *
      ∑ m ∈ divisors P, if (d * m) ^ 2 ≤ y ∧ m.Coprime d then g m else 0
  else 0

-- This notation traditionally uses λ, which is unavailable in lean
set_option quotPrecheck false
local notation3 "γ" => SelbergSieve.selbergWeights s

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ P) :
    γ d = 0 := by
  rw [selbergWeights, ite_eq_right hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ y) :
    γ d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => ite_eq_right ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

@[aesop safe]
theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ P) :
    0 ≤ γ d * μ d := by
  dsimp only [selbergWeights]
  rw [ite_eq_left hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (ν d)⁻¹ * g d * S⁻¹ * ∑ m ∈ divisors P,
          if (d * m) ^ 2 ≤ y ∧ Coprime m d then g m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

lemma sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [ite_eq_right]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[ite_eq_left]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply ite_eq_right; revert hmlk; contrapose; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply ite_eq_right;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

--Important facts about the selberg weights
theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    ν d * γ d =
      S⁻¹ * μ d *
        ∑ l ∈ divisors P, if d ∣ l ∧ l ^ 2 ≤ y then g l else 0 := by
  by_cases h_dvd : d ∣ P
  swap
  · dsimp only [selbergWeights]; rw [ite_eq_right h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [ite_eq_right]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [ite_eq_left h_dvd]
  repeat rw [mul_sum]
  -- change of variables l=m*d
  apply symm
  rw [sum_mul_subst d P]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans ((ν d)⁻¹ * (ν d) * g d * μ d / S * g m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [ite_eq_right, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors P) :
    (∑ d ∈ divisors P, if l ∣ d then ν d * γ d else 0) =
      if l ^ 2 ≤ y then g l * μ l * S⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors P, if l ∣ d then ν d * γ d else 0) =
        ∑ d ∈ divisors P, ∑ k ∈ divisors P,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ y then g k * S⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors P, if k ^ 2 ≤ y then
            (∑ d ∈ divisors P, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * g k * S⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ y then g l * μ l * S⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors P) l (fun _ => if l^2 ≤ y then g l * μ l * S⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared γ

set_option quotPrecheck false
local notation3 "μ⁺" => SelbergSieve.selbergMuPlus s

theorem weight_one_of_selberg : γ 1 = 1 := by
  dsimp only [selbergWeights]
  rw [ite_eq_left (one_dvd P), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ y) : μ⁺ d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ y _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨μ⁺, upperMoebius_of_lambda_sq γ (s.weight_one_of_selberg)⟩

-- proved for general lambda squared sieves
theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) μ⁺ =
      ∑ l ∈ divisors P,
        1 / g l *
          (∑ d ∈ divisors P, if l ∣ d then ν d * γ d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) μ⁺ = S⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors P, (if l ^ 2 ≤ y then g l * (S⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/g l * g l * g l * (μ l:ℝ)^2  * (S⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

lemma eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private lemma _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors P) (hm : m ∈ divisors P) :
    k * m ∣ P ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ y ↔
    (k * m) ^ 2 ≤ y ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ P) :
    S ≥ γ d * ↑(μ d) * S := by
  calc
  _ = (∑ k ∈ divisors P, ∑ l ∈ divisors P, if k = d.gcd l ∧ l ^ 2 ≤ y then g l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors P,
          if k ∣ d then
            g k * ∑ m ∈ divisors P, if (k * m) ^ 2 ≤ y ∧ m.Coprime d then g m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [ite_eq_right]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k P, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply ite_eq_right
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors P, if k ∣ d
          then g k * ∑ m ∈ divisors P, if (d * m) ^ 2 ≤ y ∧ m.Coprime d then g m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans (S * S⁻¹ * (μ d:ℝ)^2 * (ν d)⁻¹ * g d * (∑ m ∈ divisors P, if (d*m) ^ 2 ≤ y ∧
      Coprime m d then g m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [ite_eq_left hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |γ d| ≤ 1 := by
  by_cases hdP : d ∣ P
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*S ≥ γ d * ↑(μ d) * S := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : γ d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]


theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors P) :
    |μ⁺ n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then γ d1 * γ d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then γ d1 * γ d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then γ d1 * γ d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [ite_eq_left h, ite_eq_left h]
      exact (mul_le_of_le_one_left (abs_nonneg <| γ d2) (s.selberg_bound_weights d1)).trans
        (s.selberg_bound_weights d2)
    rw [ite_eq_right h, ite_eq_right h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) μ⁺ ≤
      ∑ d ∈ divisors P, if (d : ℝ) ≤ y then (3:ℝ) ^ ω d * |R d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| R d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      X / S +
        ∑ d ∈ divisors P, if (d : ℝ) ≤ y then (3:ℝ) ^ ω d * |R d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ X * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve

-- ===== SelbergBounds
/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/


/-!
# Bounds for the Selberg sieve
This file proves a number of results to help bound `Sieve.selbergSum`

## Main Results
* `selbergBoundingSum_ge_sum_div`: If `ν` is completely multiplicative then `S ≥ ∑_{n ≤ √y}, ν n`
* `boundingSum_ge_log`: If `ν n = 1 / n` then `S ≥ log y / 2`
* `rem_sum_le_of_const`: If `R_d ≤ C` then the error term is at most `C * y * (1 + log y)^3`
-/

set_option lang.lemmaCmd true

open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

noncomputable section
namespace Sieve

lemma prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

lemma primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply prodDistinctPrimes_squarefree
  simp_rw [Finset.mem_filter];
  exact fun _ h => h.2

theorem zeta_pos_of_prime : ∀ (p : ℕ), Nat.Prime p → (0:ℝ) < (↑ζ:ArithmeticFunction ℝ) p := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right (Nat.Prime.ne_zero hp)]
  norm_num

theorem zeta_lt_self_of_prime : ∀ (p : ℕ), Nat.Prime p → (↑ζ:ArithmeticFunction ℝ) p < (p:ℝ) := by
  intro p hp
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right (Nat.Prime.ne_zero hp)]
  norm_num;
  exact Nat.succ_le_iff.mp (Nat.Prime.two_le hp)

theorem prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by
  unfold primorial
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ i, i ∈ Finset.filter Nat.Prime (Finset.range (n + 1)) ∧ p ∣ i :=
      hp.prime.exists_mem_finset_dvd h
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [prime_dvd_prime_iff_eq (Nat.Prime.prime hp) (Nat.Prime.prime hq.1.2)] at hq
    rw [hq.2]
    exact Nat.lt_succ_iff.mp hq.1.1
  · intro h
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr h, hp⟩

theorem siftedSum_eq (s : SelbergSieve) (hw : ∀ i ∈ s.support, s.weights i = 1) (z : ℝ)
    (hz : 1 ≤ z) (hP : s.prodPrimes = primorial (Nat.floor z)) :
    siftedSum (s := s.toBoundingSieve) =
    (s.support.filter (fun d => ∀ p:ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  dsimp only [siftedSum]
  rw [Finset.card_eq_sum_ones, ←Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr
  · rw [hP]
    ext d; constructor
    · intro hd
      rw [Finset.mem_filter] at *
      constructor
      · exact hd.1
      · intro p hpp hpy
        rw [←Nat.Prime.coprime_iff_not_dvd hpp]
        apply Nat.Coprime.coprime_dvd_left _ hd.2
        rw [prime_dvd_primorial_iff _ _ hpp]
        apply Nat.le_floor hpy
    · intro h
      rw [Finset.mem_filter] at *
      constructor
      · exact h.1
      refine Nat.coprime_of_dvd ?_
      intro p hp
      erw [prime_dvd_primorial_iff _ _ hp]
      intro hpy
      apply h.2 p hp
      trans ↑(Nat.floor z)
      · norm_cast
      · apply Nat.floor_le
        linarith only [hz]
  simp_rw [Nat.cast_one]
  intro x hx
  simp only [Finset.mem_filter] at hx
  apply hw x hx.1

def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b

namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta : CompletelyMultiplicative ζ := by
  unfold CompletelyMultiplicative
  simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
    mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
    true_and, ← ite_or, or_comm, implies_true]

theorem id : CompletelyMultiplicative ArithmeticFunction.id := by
    constructor <;> simp

theorem pmul (f g : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
  constructor
  · rw [pmul_apply, hf.1, hg.1, mul_one]
  intro a b
  simp_rw [pmul_apply, hf.2, hg.2]; ring

theorem pdiv {f g : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
  constructor
  · rw [pdiv_apply, hf.1, hg.1, div_one]
  intro a b
  simp_rw [pdiv_apply, hf.2, hg.2]; ring

theorem isMultiplicative {f : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩

theorem apply_pow (f : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]

end CompletelyMultiplicative

theorem prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [hf.apply_pow]

theorem prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
  rw [Finset.prod_sum]
  let i : (a:_) → (ha : a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
    fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
  have hfact_i : ∀ a ha,
      ∀ p , Nat.factorization (i a ha) p = if hp : p ∈ d.primeFactors then a p hp else 0 := by
    intro a ha p
    by_cases hp : p ∈ d.primeFactors
    · rw [dite_eq_left hp, Nat.factorization_prod, Finset.sum_apply',
        Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
      · ring
      · intro q _ hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
        · push Not
          exact fun _ => hq
        · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
        · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
      · intro h
        exfalso
        exact h (Finset.mem_attach _ _)
      · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
          (List.mem_toFinset.mp q.2)))
    · rw [dite_eq_right hp]
      by_cases hpp : p.Prime
      swap
      · apply Nat.factorization_eq_zero_of_not_prime _ hpp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hp_dvd
      obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
      apply hp
      rw [Nat.mem_primeFactors]
      constructor
      · exact hpp
      refine ⟨?_, hd.ne_zero⟩
      trans q
      · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
      · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq

  have hi_ne_zero : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ≠ 0 := by
    intro a ha
    erw [Finset.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
      (List.mem_toFinset.mp p.property)))
  have hi : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro a ha
    rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
      (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finsupp.le_iff]; intro p _
      rw [hfact_i a ha]
      by_cases hp : p ∈ d.primeFactors
      · rw [dite_eq_left hp]
        rw [Nat.factorization_pow, Finsupp.smul_apply]
        simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
        trans (M • 1)
        · norm_num
          exact (ha p hp).2
        · gcongr
          rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
          rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
          exact hp.2
      · rw [dite_eq_right hp]; norm_num
    · apply pow_ne_zero _ hd.ne_zero
    · rw [Finsupp.le_iff]; intro p hp
      rw [Nat.support_factorization] at hp
      rw [hfact_i a ha]
      rw [dite_eq_left hp]
      trans 1
      · exact hd.natFactorization_le_one p
      simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
      exact (ha p hp).1

  have h : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
    intro a ha
    apply symm
    apply hf.isMultiplicative.map_prod
    intro x _ y _ hxy
    simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
    apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
    apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
    have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
    rw [Nat.Prime.coprime_iff_not_dvd hxp]
    rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
      (List.mem_toFinset.mp y.2)]
    exact fun hc => hxy (Subtype.ext hc)

  have i_inj : ∀ a ha b hb, i a ha = i b hb → a = b := by
    intro a ha b hb hiab
    apply_fun Nat.factorization at hiab
    ext p hp
    obtain hiabp := DFunLike.ext_iff.mp hiab p
    rw [hfact_i a ha, hfact_i b hb, dite_eq_left hp, dite_eq_left hp] at hiabp
    exact hiabp

  have i_surj : ∀ (b : ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
    intro b hb
    have h : (fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
      rw [Finset.mem_pi]; intro p hp
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter] at hb
      have hb_ne_zero : b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
        · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
      · rw [Nat.mem_divisors] at hb
        trans Nat.factorization (d^M) p
        · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : d.factorization p ≤ 1 := by
          apply hd.natFactorization_le_one
        exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
    use (fun p _ => Nat.factorization b p)
    use h
    apply Nat.eq_of_factorization_eq
    · apply hi_ne_zero _ h
    · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
    intro p
    rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
    rw [Finset.mem_filter, Nat.mem_divisors] at hb
    by_cases hp : p ∈ d.primeFactors
    · rw [dite_eq_left hp]
    · rw [dite_eq_right hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
      rw [Nat.mem_primeFactors] at hp
      left
      push Not at hp
      by_cases hpp : p.Prime
      · right; intro h
        apply absurd (hp hpp)
        push Not
        exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
      · left; exact hpp

  exact Finset.sum_bij i hi i_inj i_surj h

theorem prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply Finset.prod_primes_dvd _ h' h

lemma sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  refine Iff.mpr Real.sqrt_le_iff ?_
  constructor
  · linarith
  refine le_self_pow₀ hx ?right.h
  norm_num

lemma Nat.squarefree_dvd_pow (a b N : ℕ) (ha : Squarefree a) (hab : a ∣ b ^ N) : a ∣ b := by
  by_cases hN : N=0
  · rw [hN, pow_zero, Nat.dvd_one] at hab
    rw [hab]; simp
  rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
  exact hab

/-
Proposed generalisation :

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve)
    (hnu : CompletelyMultiplicative s.nuDivSelf) (hnu_nonneg : ∀ n, 0 ≤ s.nuDivSelf n)
    (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nuDivSelf p < 1):
    s.selbergBoundingSum ≥ ∑ m in
      (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter (fun m => ∀ p, p.Prime → p ∣ m → p ∣ s.prodPrimes),
      s.nu m
-/

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve) (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · apply hP p <| Nat.prime_of_mem_primeFactors hp
          trans (m:ℝ)
          · exact_mod_cast Nat.le_of_mem_primeFactors hp
          trans (Real.sqrt s.level)
          · exact hm.2
          apply sqrt_le_self s.level s.one_le_level
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

theorem boundingSum_ge_sum (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ) := by
  trans ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), (ζ : ArithmeticFunction ℝ).pdiv .id m
  · rw[←hnu]
    apply selbergBoundingSum_ge_sum_div
    · intro p hpp hple
      apply hP p hpp hple
    · rw[hnu]
      exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id
    · intro n
      rw[hnu]
      apply div_nonneg
      · by_cases h : n = 0 <;> simp[h]
      simp
    · intro p hpp _
      rw[hnu]
      simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one,
        ArithmeticFunction.id_apply]
      rw [ite_eq_right, one_div]
      · apply inv_lt_one_of_one_lt₀; norm_cast
        exact hpp.one_lt
      exact hpp.ne_zero
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Icc] at hm
  simp only [one_div, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne (show m ≠ 0 by omega), Nat.cast_one,
    ArithmeticFunction.id_apply];

theorem boundingSum_ge_log (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)  :
    s.selbergBoundingSum ≥ Real.log (s.level) / 2 := by
  trans (∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ))
  · exact boundingSum_ge_sum s hnu hP
  trans (Real.log <| Real.sqrt s.level)
  · rw [ge_iff_le]; simp_rw[one_div]
    apply Aux.log_le_sum_inv (Real.sqrt s.level)
    rw [Real.le_sqrt] <;> linarith[s.one_le_level]
  · apply ge_of_eq
    refine Real.log_sqrt ?h.hx
    linarith[s.one_le_level]

open ArithmeticFunction

theorem rem_sum_le_of_const (s : SelbergSieve) (C : ℝ) (hrem : ∀ d > 0, |rem (s := s.toBoundingSieve) d| ≤ C) :
    ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
      ≤ C * s.level * (1+Real.log s.level)^3 := by
  rw [←Finset.sum_filter]
  trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
  · gcongr with d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    apply hrem d
    apply Nat.pos_of_ne_zero
    apply ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1
  rw [←Finset.sum_mul, mul_comm, mul_assoc]
  gcongr
  · linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 (by norm_num)]
  rw [Finset.sum_filter]
  apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
  apply prodPrimes_squarefree

end Sieve
end


-- ===== Instance: the two-form sieve for (i n + 1)(b n + 1)

namespace Erdos456TwoForm

open Finset Erdos456Sieve

/-- The primes we sift by: primes up to `W` not dividing `E`. -/
def siftPrimes (W E : ℕ) : Finset ℕ := (range (W + 1)).filter (fun p ↦ p.Prime ∧ ¬ p ∣ E)

/-- Their product. -/
def P (W E : ℕ) : ℕ := ∏ p ∈ siftPrimes W E, p

lemma siftPrimes_prime {W E p : ℕ} (hp : p ∈ siftPrimes W E) : p.Prime :=
  (mem_filter.mp hp).2.1

lemma primeFactors_P (W E : ℕ) : (P W E).primeFactors = siftPrimes W E :=
  Nat.primeFactors_prod (fun _ hp ↦ siftPrimes_prime hp)

lemma P_squarefree (W E : ℕ) : Squarefree (P W E) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (siftPrimes_prime hp) (siftPrimes_prime hq)).mpr hpq)
  · intro p hp
    exact (siftPrimes_prime hp).squarefree

lemma P_ne_zero (W E : ℕ) : P W E ≠ 0 := (P_squarefree W E).ne_zero

lemma omega_eq_card (n : ℕ) : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

/-- The density function `ν(d) = ∏_{p ∣ d} 2/p`. -/
noncomputable def nu2 : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p ↦ (2 : ℝ) / p)

lemma nu2_apply_of_squarefree {d : ℕ} (hd : Squarefree d) :
    nu2 d = (2 : ℝ) ^ d.primeFactors.card / d := by
  rw [nu2, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero, prod_div_distrib, prod_const]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

lemma nu2_prime {p : ℕ} (hp : p.Prime) : nu2 p = 2 / p := by
  rw [nu2_apply_of_squarefree hp.squarefree, hp.primeFactors, card_singleton, pow_one]

/-- The two-form sieve. Requires `E` divisible by `6`, so every sifting prime is at least `5`. -/
noncomputable def sieve (i b X W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) : SelbergSieve where
  support := (range X).image (fun n ↦ (i * n + 1) * (b * n + 1))
  prodPrimes := P W E
  prodPrimes_squarefree := P_squarefree W E
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := X
  nu := nu2
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := fun p hp _ ↦ by rw [nu2_prime hp]; have := hp.pos; positivity
  nu_lt_one_of_prime := fun p hp hpP ↦ by
    rw [nu2_prime hp]
    have hpS : p ∈ siftPrimes W E := by
      rw [← primeFactors_P]; exact Nat.mem_primeFactors.mpr ⟨hp, hpP, P_ne_zero W E⟩
    have hnot : ¬ p ∣ E := (mem_filter.mp hpS).2.2
    have h2 : p ≠ 2 := by rintro rfl; exact hnot ((by norm_num : 2 ∣ 6).trans hE)
    have h3 : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast h3
    rw [div_lt_one (by linarith)]
    linarith
  level := (W : ℝ) ^ 4
  one_le_level := by
    have : (1 : ℝ) ≤ W := by exact_mod_cast hW
    exact one_le_pow₀ this

lemma sifting_prime_ge_five {W E p : ℕ} (hE : 6 ∣ E) (hp : p ∈ siftPrimes W E) : 5 ≤ p := by
  have hpp := siftPrimes_prime hp
  have hnot : ¬ p ∣ E := (mem_filter.mp hp).2.2
  have h2 : p ≠ 2 := by rintro rfl; exact hnot ((by norm_num : 2 ∣ 6).trans hE)
  have h3 : p ≠ 3 := by rintro rfl; exact hnot ((by norm_num : 3 ∣ 6).trans hE)
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by norm_num)
  have := hpp.two_le
  omega

/-- The remainder is at most `2^ω(d)` on divisors of the sifting product. Requires `1 ≤ i < b`
and `E` divisible by `i * b * (b - i)`. -/
lemma rem_le (i b X W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) (hi : 1 ≤ i) (hib : i < b)
    (hEib : i * b * (b - i) ∣ E) {d : ℕ} (hd : d ∣ P W E) :
    |BoundingSieve.rem (s := (sieve i b X W E hE hW).toBoundingSieve) d| ≤
      (2 : ℝ) ^ d.primeFactors.card := by
  classical
  have hsq : Squarefree d := (P_squarefree W E).squarefree_of_dvd hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  -- Every prime of `d` is good.
  have hgood : ∀ p, p.Prime → p ∣ d → ¬ p ∣ i ∧ ¬ p ∣ b ∧ ((i : ZMod p) ≠ (b : ZMod p)) := by
    intro p hp hpd
    have hpS : p ∈ siftPrimes W E := by
      rw [← primeFactors_P]; exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, P_ne_zero W E⟩
    have hnot : ¬ p ∣ E := (mem_filter.mp hpS).2.2
    refine ⟨fun h ↦ hnot ((h.trans (Dvd.intro _ rfl : i ∣ i * b)).trans
        ((Dvd.intro _ rfl : i * b ∣ i * b * (b - i)).trans hEib)),
      fun h ↦ hnot ((h.trans (Dvd.intro_left _ rfl : b ∣ i * b)).trans
        ((Dvd.intro _ rfl : i * b ∣ i * b * (b - i)).trans hEib)), ?_⟩
    intro hcong
    apply hnot
    have hsub : p ∣ b - i := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hib.le, hcong, sub_self]
    exact (hsub.trans (Dvd.intro_left _ rfl : b - i ∣ i * b * (b - i))).trans hEib
  have hR := card_rroots_squarefree i b d hsq hgood
  have happrox := count_approx i b d X hd0
  rw [hR] at happrox
  -- `multSum d` is the count of `n < X` with `d ∣ f n`.
  have hinj : Set.InjOn (fun n ↦ (i * n + 1) * (b * n + 1)) (range X : Set ℕ) := by
    intro m _ n _ hmn
    simp only at hmn
    have hb1 : 1 ≤ b := by omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : (i * m + 1) * (b * m + 1) < (i * n + 1) * (b * n + 1) :=
        Nat.mul_lt_mul'' (by nlinarith) (by nlinarith)
      omega
    · have : (i * n + 1) * (b * n + 1) < (i * m + 1) * (b * m + 1) :=
        Nat.mul_lt_mul'' (by nlinarith) (by nlinarith)
      omega
  have hmult : BoundingSieve.multSum (s := (sieve i b X W E hE hW).toBoundingSieve) d =
      (((range X).filter (fun n ↦ d ∣ (i * n + 1) * (b * n + 1))).card : ℝ) := by
    simp only [BoundingSieve.multSum, sieve]
    rw [sum_image (fun m hm n hn h ↦ hinj hm hn h), ← sum_filter, sum_const, nsmul_eq_mul,
      mul_one]
  simp only [BoundingSieve.rem]
  rw [hmult]
  simp only [sieve]
  rw [nu2_apply_of_squarefree hsq]
  convert happrox using 2 <;> push_cast <;> ring

end Erdos456TwoForm


-- ===== Instance part 2: main term, the log lower bound, and the final two-form bound

namespace Erdos456TwoForm

open Finset Erdos456Sieve

lemma totient_eq_prod {l : ℕ} (hl : Squarefree l) :
    (l.totient : ℝ) = ∏ p ∈ l.primeFactors, ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors l
  rw [Nat.prod_primeFactors_of_squarefree hl] at h
  have hl0 : 0 < l := Nat.pos_of_ne_zero hl.ne_zero
  have h' : l.totient = ∏ p ∈ l.primeFactors, (p - 1) := by
    rw [mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_left hl0 h
  rw [h', Nat.cast_prod]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

lemma card_divisors_sq {l : ℕ} (hl : Squarefree l) :
    l.divisors.card = 2 ^ l.primeFactors.card := by
  rw [Nat.card_divisors hl.ne_zero, ← prod_const]
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hl (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp)]

lemma prod_primeFactors_inv {l : ℕ} (hl : Squarefree l) :
    (1 : ℝ) / l = ∏ p ∈ l.primeFactors, (1 : ℝ) / p := by
  rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hl]

lemma sieve_nu (i b X W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) :
    (sieve i b X W E hE hW).toBoundingSieve.nu = nu2 := rfl

/-- The two-form Selberg weights dominate `τ(l)/φ(l)` on divisors of the sifting product. -/
lemma tau_div_phi_le_g (i b X W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) {l : ℕ} (hl : l ∣ P W E) :
    ((l.divisors.card : ℕ) : ℝ) / l.totient ≤
      SelbergSieve.selbergTerms (sieve i b X W E hE hW).toBoundingSieve l := by
  have hsq : Squarefree l := (P_squarefree W E).squarefree_of_dvd hl
  rw [SelbergSieve.selbergTerms_apply, card_divisors_sq hsq, totient_eq_prod hsq, sieve_nu,
    nu2, ArithmeticFunction.prodPrimeFactors_apply hsq.ne_zero, ← prod_mul_distrib]
  push_cast
  rw [show (2 : ℝ) ^ l.primeFactors.card = ∏ _p ∈ l.primeFactors, (2 : ℝ) from
    (prod_const _).symm, ← prod_div_distrib]
  apply prod_le_prod₀
  · intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  · intro p hp
    have hpP : p ∈ siftPrimes W E := by
      rw [← primeFactors_P]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans hl, P_ne_zero W E⟩
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast sifting_prime_ge_five hE hpP
    have hnup : (ArithmeticFunction.prodPrimeFactors fun p : ℕ ↦ (2 : ℝ) / p) p = 2 / p :=
      nu2_prime (Nat.prime_of_mem_primeFactors hp)
    rw [hnup]
    have h1 : (0 : ℝ) < p - 1 := by linarith
    have h2 : (0 : ℝ) < p - 2 := by linarith
    have h3 : (1 : ℝ) - 2 / p = (p - 2) / p := by field_simp
    rw [h3, one_div_div, show (2 : ℝ) / p * (p / (p - 2)) = 2 / (p - 2) by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) h2 (by linarith)

lemma sq_le_iff {l W : ℕ} : ((l : ℝ) ^ 2 ≤ (W : ℝ) ^ 4) ↔ l ≤ W ^ 2 := by
  rw [show (W : ℝ) ^ 4 = ((W : ℝ) ^ 2) ^ 2 by ring,
    pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)]
  exact_mod_cast Iff.rfl

/-- The two-form bounding sum is at least `(2/3)` times the square of the one-form sum. -/
lemma boundingSum_ge (i b X W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) :
    (2 / 3) * oneSum (P W E) W ^ 2 ≤ SelbergSieve.selbergBoundingSum (sieve i b X W E hE hW) := by
  have h := main_term_bound_two_thirds (P W E) W (P_squarefree W E)
    (fun p hp ↦ sifting_prime_ge_five hE (by rwa [primeFactors_P] at hp))
    (SelbergSieve.selbergTerms (sieve i b X W E hE hW).toBoundingSieve)
    (fun l hl ↦ tau_div_phi_le_g i b X W E hE hW (Nat.dvd_of_mem_divisors hl))
  refine h.trans (le_of_eq ?_)
  unfold SelbergSieve.selbergBoundingSum
  rw [sum_filter]
  apply sum_congr rfl
  intro l _
  simp only [sieve]
  congr 1
  apply propext
  push_cast
  exact sq_le_iff.symm

/-- The one-form sieve used only for its bounding sum: `ν(d) = 1/d`, sifting all primes up to `W²`. -/
noncomputable def dummy (W : ℕ) (hW : 1 ≤ W) : SelbergSieve where
  support := ∅
  prodPrimes := primorial (W ^ 2)
  prodPrimes_squarefree := squarefree_primorial _
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := 0
  nu := (ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ ↦ by
    simp [ite_eq_right hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  level := (W : ℝ) ^ 2
  one_le_level := by
    have : (1 : ℝ) ≤ W := by exact_mod_cast hW
    exact one_le_pow₀ this

lemma dummy_nu_apply {n : ℕ} (hn : n ≠ 0) (W : ℕ) (hW : 1 ≤ W) :
    (dummy W hW).toBoundingSieve.nu n = 1 / n := by
  show ((ArithmeticFunction.zeta : ArithmeticFunction ℝ).pdiv .id) n = 1 / n
  simp [ArithmeticFunction.pdiv_apply, hn]

lemma dummy_g {W : ℕ} (hW : 1 ≤ W) {l : ℕ} (hl : Squarefree l) :
    SelbergSieve.selbergTerms (dummy W hW).toBoundingSieve l = 1 / l.totient := by
  rw [SelbergSieve.selbergTerms_apply, dummy_nu_apply hl.ne_zero, prod_primeFactors_inv hl,
    ← prod_mul_distrib, totient_eq_prod hl, one_div, ← prod_inv_distrib]
  apply prod_congr rfl
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  rw [dummy_nu_apply (Nat.prime_of_mem_primeFactors hp).ne_zero]
  field_simp

lemma mem_sqfreeUpTo_dvd {W d : ℕ} (hd : d ∈ sqfreeUpTo W) (S : Finset ℕ)
    (hS : ∀ p, p.Prime → p ≤ W → p ∣ d → p ∈ S) : d ∣ ∏ p ∈ S, p := by
  simp only [sqfreeUpTo, mem_filter, mem_Icc] at hd
  obtain ⟨⟨hd1, hdW⟩, hsq⟩ := hd
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  apply prod_dvd_prod_of_subset
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  exact hS p hpp ((Nat.le_of_dvd (by omega) hpd).trans hdW) hpd

/-- `Σ_{d ≤ W squarefree} 1/φ(d) ≥ log W`, from the ported one-form bound. -/
lemma sqfree_sum_ge_log (W : ℕ) (hW : 1 ≤ W) :
    Real.log W ≤ ∑ d ∈ sqfreeUpTo W, (1 : ℝ) / d.totient := by
  have h := Sieve.boundingSum_ge_log (dummy W hW) rfl (by
    intro p hp hple
    show p ∣ primorial (W ^ 2)
    unfold primorial
    apply dvd_prod_of_mem
    simp only [mem_filter, mem_range]
    refine ⟨?_, hp⟩
    have : (p : ℝ) ≤ ((W ^ 2 : ℕ) : ℝ) := by push_cast; exact hple
    have : p ≤ W ^ 2 := by exact_mod_cast this
    omega)
  have hlog : Real.log ((dummy W hW).level) / 2 = Real.log W := by
    show Real.log ((W : ℝ) ^ 2) / 2 = Real.log W
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog] at h
  refine h.trans (le_of_eq ?_)
  unfold SelbergSieve.selbergBoundingSum
  rw [← sum_filter]
  apply sum_congr
  · ext l
    simp only [mem_filter, Nat.mem_divisors, sqfreeUpTo, mem_Icc]
    constructor
    · rintro ⟨⟨hl, hP0⟩, hl2⟩
      have hsq : Squarefree l := (squarefree_primorial _).squarefree_of_dvd hl
      have hlW : l ≤ W := by
        have : (l : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 := hl2
        have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
        exact_mod_cast this
      exact ⟨⟨Nat.pos_of_ne_zero hsq.ne_zero, hlW⟩, hsq⟩
    · rintro ⟨⟨hl1, hlW⟩, hsq⟩
      refine ⟨⟨?_, (squarefree_primorial _).ne_zero⟩, ?_⟩
      · have := mem_sqfreeUpTo_dvd (W := W) (d := l)
          (by simp only [sqfreeUpTo, mem_filter, mem_Icc]; exact ⟨⟨hl1, hlW⟩, hsq⟩)
          ((range (W ^ 2 + 1)).filter Nat.Prime)
          (fun p hp hpW _ ↦ by
            simp only [mem_filter, mem_range]
            refine ⟨?_, hp⟩
            nlinarith)
        exact this
      · show (l : ℝ) ^ 2 ≤ (W : ℝ) ^ 2
        have : (l : ℝ) ≤ W := by exact_mod_cast hlW
        nlinarith
  · intro l hl
    exact dummy_g hW (mem_filter.mp hl).2

/-- `F(E) = Σ_{e ∣ E} 1/φ(e)`, the singular factor. -/
noncomputable def F (E : ℕ) : ℝ := ∑ e ∈ E.divisors, (1 : ℝ) / e.totient

lemma F_pos {E : ℕ} (hE : E ≠ 0) : 0 < F E := by
  unfold F
  apply sum_pos
  · intro e he
    have : 0 < e.totient := Nat.totient_pos.mpr (Nat.pos_of_mem_divisors he)
    positivity
  · exact ⟨1, Nat.one_mem_divisors.mpr hE⟩

/-- The one-form sum over the sifting primes is at least `log W / F(E)`. -/
lemma oneSum_ge (W E : ℕ) (hW : 1 ≤ W) (hE : E ≠ 0) :
    Real.log W / F E ≤ oneSum (P W E) W := by
  have hF := F_pos hE
  have h1 := sum_le_divisor_factor_mul W E hE
  have h2 := sqfree_sum_ge_log W hW
  have h3 : ∑ d ∈ sqfreeCoprimeUpTo W E, (1 : ℝ) / d.totient ≤ oneSum (P W E) W := by
    unfold oneSum
    apply sum_le_sum_of_subset_of_nonneg
    · intro d hd
      simp only [sqfreeCoprimeUpTo, mem_filter] at hd
      obtain ⟨hdS, hcop⟩ := hd
      simp only [divUpTo, mem_filter, Nat.mem_divisors]
      refine ⟨⟨mem_sqfreeUpTo_dvd hdS (siftPrimes W E) (fun p hp hpW hpd ↦ ?_), P_ne_zero W E⟩, ?_⟩
      · simp only [siftPrimes, mem_filter, mem_range]
        refine ⟨by omega, hp, fun hpE ↦ ?_⟩
        exact (Nat.Prime.coprime_iff_not_dvd hp).mp (Nat.Coprime.coprime_dvd_left hpd hcop) hpE
      · simp only [sqfreeUpTo, mem_filter, mem_Icc] at hdS
        exact hdS.1.2
    · intro d _ _
      positivity
  rw [div_le_iff₀ hF]
  unfold F at hF ⊢
  nlinarith

end Erdos456TwoForm


-- ===== Instance part 3: the final two-form upper bound

namespace Erdos456TwoForm

open Finset Erdos456Sieve

lemma f_injOn (i b X : ℕ) (hi : 1 ≤ i) (hib : i < b) :
    Set.InjOn (fun n ↦ (i * n + 1) * (b * n + 1)) (range X : Set ℕ) := by
  intro m _ n _ hmn
  simp only at hmn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : (i * m + 1) * (b * m + 1) < (i * n + 1) * (b * n + 1) :=
      Nat.mul_lt_mul'' (by nlinarith) (by nlinarith)
    omega
  · have : (i * n + 1) * (b * n + 1) < (i * m + 1) * (b * m + 1) :=
      Nat.mul_lt_mul'' (by nlinarith) (by nlinarith)
    omega

/-- **Two-form upper bound.** For `1 ≤ i < b`, `E` a nonzero multiple of `6 i b (b - i)` and
`W ≥ 2`, the number of `n < X` with `i n + 1` and `b n + 1` both prime is at most
`(3/2) F(E)² X / (log W)² + W⁴ (1 + log W⁴)⁶ + W`, where `F(E) = Σ_{e ∣ E} 1/φ(e)`. -/
theorem two_form_bound (i b X W E : ℕ) (hE6 : 6 ∣ E) (hE0 : E ≠ 0)
    (hEib : i * b * (b - i) ∣ E) (hi : 1 ≤ i) (hib : i < b) (hW : 2 ≤ W) :
    (((range X).filter (fun n ↦ (i * n + 1).Prime ∧ (b * n + 1).Prime)).card : ℝ) ≤
      (3 / 2) * F E ^ 2 * X / Real.log W ^ 2 +
        (W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W := by
  classical
  have hW1 : 1 ≤ W := by omega
  set s := sieve i b X W E hE6 hW1 with hs
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlog : 0 < Real.log W := Real.log_pos (by linarith)
  have hF := F_pos hE0
  -- Main term.
  have hone := oneSum_ge W E hW1 hE0
  have hq0 : 0 ≤ Real.log W / F E := by positivity
  have hS : (2 / 3) * (Real.log W / F E) ^ 2 ≤ SelbergSieve.selbergBoundingSum s := by
    refine le_trans ?_ (boundingSum_ge i b X W E hE6 hW1)
    gcongr
  have hSpos : 0 < SelbergSieve.selbergBoundingSum s := lt_of_lt_of_le (by positivity) hS
  have hmain : (X : ℝ) / SelbergSieve.selbergBoundingSum s ≤ (3 / 2) * F E ^ 2 * X / Real.log W ^ 2 := by
    calc (X : ℝ) / SelbergSieve.selbergBoundingSum s ≤ X / ((2 / 3) * (Real.log W / F E) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = (3 / 2) * F E ^ 2 * X / Real.log W ^ 2 := by field_simp
  -- Error term.
  have hy : (1 : ℝ) ≤ (W : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have herr : (∑ d ∈ (P W E).divisors, if (d : ℝ) ≤ (W : ℝ) ^ 4 then
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0) ≤
      (W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 := by
    calc _ ≤ ∑ d ∈ (P W E).divisors, if (d : ℝ) ≤ (W : ℝ) ^ 4 then
            ((6 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors d else 0 := by
          apply sum_le_sum
          intro d hd
          split_ifs
          · have hr := rem_le i b X W E hE6 hW1 hi hib hEib (Nat.dvd_of_mem_divisors hd)
            rw [← omega_eq_card] at hr
            calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
                  |BoundingSieve.rem (s := s.toBoundingSieve) d|
                ≤ 3 ^ ArithmeticFunction.cardDistinctFactors d *
                    2 ^ ArithmeticFunction.cardDistinctFactors d := by gcongr
              _ = ((6 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors d := by
                  rw [← mul_pow]; norm_num
          · exact le_rfl
      _ ≤ _ := Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow _ hy (P_squarefree W E)
  have hsel := SelbergSieve.selberg_bound_simple s
  -- Primes `> W` are coprime to the sifting product.
  have hcop : ∀ q, q.Prime → W < q → Nat.Coprime (P W E) q := by
    intro q hq hWq
    rw [Nat.coprime_comm]
    apply (Nat.Prime.coprime_iff_not_dvd hq).mpr
    intro hqP
    have : q ∈ siftPrimes W E := by
      rw [← primeFactors_P]; exact Nat.mem_primeFactors.mpr ⟨hq, hqP, P_ne_zero W E⟩
    simp only [siftPrimes, mem_filter, mem_range] at this
    omega
  -- The sifted sum counts `n < X` with `f n` coprime to `P`.
  have hsift : BoundingSieve.siftedSum (s := s.toBoundingSieve) =
      (((range X).filter (fun n ↦ Nat.Coprime (P W E) ((i * n + 1) * (b * n + 1)))).card : ℝ) := by
    simp only [BoundingSieve.siftedSum, hs, sieve]
    rw [sum_image (fun m hm n hn h ↦ f_injOn i b X hi hib hm hn h), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
  have hcount : ((range X).filter (fun n ↦ (i * n + 1).Prime ∧ (b * n + 1).Prime)).card ≤
      W + ((range X).filter (fun n ↦ Nat.Coprime (P W E) ((i * n + 1) * (b * n + 1)))).card := by
    calc _ ≤ ((range X).filter (fun n ↦ n < W) ∪
            (range X).filter (fun n ↦ Nat.Coprime (P W E) ((i * n + 1) * (b * n + 1)))).card := by
          apply card_le_card
          intro n hn
          simp only [mem_filter, mem_union] at hn ⊢
          by_cases hnW : n < W
          · exact Or.inl ⟨hn.1, hnW⟩
          · right
            refine ⟨hn.1, Nat.Coprime.mul_right (hcop _ hn.2.1 ?_) (hcop _ hn.2.2 ?_)⟩
            · nlinarith
            · nlinarith
      _ ≤ ((range X).filter (fun n ↦ n < W)).card +
            ((range X).filter (fun n ↦ Nat.Coprime (P W E) ((i * n + 1) * (b * n + 1)))).card :=
          card_union_le _ _
      _ ≤ _ := by
          apply Nat.add_le_add_right
          calc ((range X).filter (fun n ↦ n < W)).card ≤ (range W).card := by
                apply card_le_card
                intro n hn
                simp only [mem_filter, mem_range] at hn ⊢
                exact hn.2
            _ = W := card_range W
  have hcountR : (((range X).filter (fun n ↦ (i * n + 1).Prime ∧ (b * n + 1).Prime)).card : ℝ) ≤
      W + BoundingSieve.siftedSum (s := s.toBoundingSieve) := by
    rw [hsift]; exact_mod_cast hcount
  have hX : BoundingSieve.totalMass (self := s.toBoundingSieve) = X := rfl
  have hlev : SelbergSieve.level (self := s) = (W : ℝ) ^ 4 := rfl
  have hP : BoundingSieve.prodPrimes (self := s.toBoundingSieve) = P W E := rfl
  rw [hX, hlev, hP] at hsel
  linarith [hsel, herr, hmain, hcountR]

end Erdos456TwoForm


-- ===== The loss estimate for step A

namespace Erdos456TwoForm

open Finset

/-- **Loss estimate.** For `b ≥ 2` and `W ≥ 2`, the number of pairs `(i, n)` with `1 ≤ i < b`,
`n < X` and both `i n + 1`, `b n + 1` prime is at most
`(3/2) U(6)² U(b)² e^216 b X / (log W)² + b (W⁴ (1 + log W⁴)⁶ + W)`. -/
theorem loss_bound (b X W : ℕ) (hb : 2 ≤ b) (hW : 2 ≤ W) :
    ∑ i ∈ Ico 1 b,
        (((range X).filter (fun n ↦ (i * n + 1).Prime ∧ (b * n + 1).Prime)).card : ℝ) ≤
      (3 / 2) * (Erdos456Avg.U 6 ^ 2 * Erdos456Avg.U b ^ 2 *
          (Real.exp (2 * (4 * 3 ^ (4 - 1))) * b)) * X / Real.log W ^ 2 +
        b * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W) := by
  have hlog : 0 < Real.log W := Real.log_pos (by exact_mod_cast (by omega : 1 < W))
  have hper : ∀ i ∈ Ico 1 b,
      (((range X).filter (fun n ↦ (i * n + 1).Prime ∧ (b * n + 1).Prime)).card : ℝ) ≤
        (3 / 2) * Erdos456Avg.F (6 * i * b * (b - i)) ^ 2 * X / Real.log W ^ 2 +
          ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W) := by
    intro i hi
    simp only [mem_Ico] at hi
    have h := two_form_bound i b X W (6 * i * b * (b - i)) ⟨i * b * (b - i), by ring⟩
      (by have : b - i ≠ 0 := by omega
          have : i ≠ 0 := by omega
          positivity)
      ⟨6, by ring⟩ hi.1 hi.2 hW
    have hF : F (6 * i * b * (b - i)) = Erdos456Avg.F (6 * i * b * (b - i)) := rfl
    rw [hF] at h
    linarith
  have havg := Erdos456Avg.sum_F_sq_le b hb
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  calc _ ≤ ∑ i ∈ Ico 1 b, ((3 / 2) * Erdos456Avg.F (6 * i * b * (b - i)) ^ 2 * X /
          Real.log W ^ 2 + ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W)) := sum_le_sum hper
    _ = (3 / 2) * (∑ i ∈ Ico 1 b, Erdos456Avg.F (6 * i * b * (b - i)) ^ 2) * X / Real.log W ^ 2 +
          (b - 1 : ℕ) * ((W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W) := by
        rw [sum_add_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, ← sum_div, ← sum_mul,
          ← mul_sum]
    _ ≤ _ := by
        have hb1 : ((b - 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast Nat.sub_le b 1
        have hpos : 0 ≤ (W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + W := by
          have : 0 ≤ Real.log ((W : ℝ) ^ 4) := Real.log_nonneg (one_le_pow₀ (by
            exact_mod_cast (by omega : 1 ≤ W)))
          positivity
        gcongr

end Erdos456TwoForm



-- ===== The three-form sieve for x (a x + 1)(c x + 1)

namespace Erdos456ThreeForm

open Finset Erdos456TwoForm

noncomputable def nu3 : ArithmeticFunction ℝ :=
  ArithmeticFunction.prodPrimeFactors (fun p ↦ (3 : ℝ) / p)

lemma nu3_apply_of_squarefree {d : ℕ} (hd : Squarefree d) :
    nu3 d = (3 : ℝ) ^ d.primeFactors.card / d := by
  rw [nu3, ArithmeticFunction.prodPrimeFactors_apply hd.ne_zero, prod_div_distrib, prod_const]
  congr 1
  rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

lemma nu3_prime {p : ℕ} (hp : p.Prime) : nu3 p = 3 / p := by
  rw [nu3_apply_of_squarefree hp.squarefree, hp.primeFactors, card_singleton, pow_one]

lemma sifting_prime_ge_seven {W E p : ℕ} (hE : 30 ∣ E) (hp : p ∈ siftPrimes W E) : 7 ≤ p := by
  have hpp := siftPrimes_prime hp
  have hnot : ¬ p ∣ E := (mem_filter.mp hp).2.2
  have h2 : p ≠ 2 := by rintro rfl; exact hnot ((by norm_num : 2 ∣ 30).trans hE)
  have h3 : p ≠ 3 := by rintro rfl; exact hnot ((by norm_num : 3 ∣ 30).trans hE)
  have h5 : p ≠ 5 := by rintro rfl; exact hnot ((by norm_num : 5 ∣ 30).trans hE)
  have h4 : p ≠ 4 := by rintro rfl; exact absurd hpp (by norm_num)
  have h6 : p ≠ 6 := by rintro rfl; exact absurd hpp (by norm_num)
  have := hpp.two_le
  omega

noncomputable def sieve3 (a c X W E : ℕ) (hE : 30 ∣ E) (hW : 1 ≤ W) : SelbergSieve where
  support := (range X).image (fun n ↦ n * (a * n + 1) * (c * n + 1))
  prodPrimes := P W E
  prodPrimes_squarefree := P_squarefree W E
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := X
  nu := nu3
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := fun p hp _ ↦ by rw [nu3_prime hp]; have := hp.pos; positivity
  nu_lt_one_of_prime := fun p hp hpP ↦ by
    rw [nu3_prime hp]
    have hpS : p ∈ siftPrimes W E := by
      rw [← primeFactors_P]; exact Nat.mem_primeFactors.mpr ⟨hp, hpP, P_ne_zero W E⟩
    have h7 : (7 : ℝ) ≤ p := by exact_mod_cast sifting_prime_ge_seven hE hpS
    rw [div_lt_one (by linarith)]
    linarith
  level := (W : ℝ) ^ 6
  one_le_level := by
    have : (1 : ℝ) ≤ W := by exact_mod_cast hW
    exact one_le_pow₀ this

lemma sieve3_nu (a c X W E : ℕ) (hE : 30 ∣ E) (hW : 1 ≤ W) :
    (sieve3 a c X W E hE hW).toBoundingSieve.nu = nu3 := rfl

lemma f3_injOn (a c X : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    Set.InjOn (fun n ↦ n * (a * n + 1) * (c * n + 1)) (range X : Set ℕ) := by
  intro m _ n _ hmn
  simp only at hmn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : m * (a * m + 1) * (c * m + 1) < n * (a * n + 1) * (c * n + 1) := by
      apply Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h (by nlinarith)) (by nlinarith)
    omega
  · have : n * (a * n + 1) * (c * n + 1) < m * (a * m + 1) * (c * m + 1) := by
      apply Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h (by nlinarith)) (by nlinarith)
    omega

/-- The remainder is at most `3^ω(d)`. Requires `a c (c - a) ∣ E` with `a < c`, or symmetric. -/
lemma rem3_le (a c X W E : ℕ) (hE : 30 ∣ E) (hW : 1 ≤ W) (ha : 1 ≤ a) (hac : a < c)
    (hEac : a * c * (c - a) ∣ E) {d : ℕ} (hd : d ∣ P W E) :
    |BoundingSieve.rem (s := (sieve3 a c X W E hE hW).toBoundingSieve) d| ≤
      (3 : ℝ) ^ d.primeFactors.card := by
  classical
  have hsq : Squarefree d := (P_squarefree W E).squarefree_of_dvd hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hgood : ∀ p, p.Prime → p ∣ d → ¬ p ∣ a ∧ ¬ p ∣ c ∧ ((a : ZMod p) ≠ (c : ZMod p)) := by
    intro p hp hpd
    have hpS : p ∈ siftPrimes W E := by
      rw [← primeFactors_P]; exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, P_ne_zero W E⟩
    have hnot : ¬ p ∣ E := (mem_filter.mp hpS).2.2
    refine ⟨fun h ↦ hnot ((h.trans (Dvd.intro _ rfl : a ∣ a * c)).trans
        ((Dvd.intro _ rfl : a * c ∣ a * c * (c - a)).trans hEac)),
      fun h ↦ hnot ((h.trans (Dvd.intro_left _ rfl : c ∣ a * c)).trans
        ((Dvd.intro _ rfl : a * c ∣ a * c * (c - a)).trans hEac)), ?_⟩
    intro hcong
    apply hnot
    have hsub : p ∣ c - a := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hac.le, hcong, sub_self]
    exact (hsub.trans (Dvd.intro_left _ rfl : c - a ∣ a * c * (c - a))).trans hEac
  have hR := Erdos456Sieve3.card_rroots3_squarefree a c d hsq hgood
  have happrox := Erdos456Sieve3.count_approx3 a c d X hd0
  have hRR : (Erdos456Sieve3.rroots3' a c d).card = 3 ^ d.primeFactors.card := hR
  rw [hRR] at happrox
  have hmult : BoundingSieve.multSum (s := (sieve3 a c X W E hE hW).toBoundingSieve) d =
      (((range X).filter (fun n ↦ d ∣ n * (a * n + 1) * (c * n + 1))).card : ℝ) := by
    simp only [BoundingSieve.multSum, sieve3]
    rw [sum_image (fun m hm n hn h ↦ f3_injOn a c X ha (by omega) hm hn h), ← sum_filter,
      sum_const, nsmul_eq_mul, mul_one]
  simp only [BoundingSieve.rem]
  rw [hmult]
  simp only [sieve3]
  rw [nu3_apply_of_squarefree hsq]
  convert happrox using 2 <;> push_cast <;> ring

/-- `Σ_{7 ≤ m ≤ N} 1/(m-1)² ≤ 1/5 - 1/(N-1)`. -/
lemma sum_Icc7_inv_sq_le (N : ℕ) (hN : 6 ≤ N) :
    ∑ m ∈ Icc 7 N, (1 / ((m : ℝ) - 1)) ^ 2 ≤ 1 / 5 - 1 / ((N : ℝ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN' : (6 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    have h1 : (0 : ℝ) < N - 1 := by linarith
    have h2 : (0 : ℝ) < N := by linarith
    have key : (1 / ((N : ℝ) + 1 - 1)) ^ 2 ≤ 1 / ((N : ℝ) - 1) - 1 / ((N : ℝ) + 1 - 1) := by
      rw [show (N : ℝ) + 1 - 1 = N by ring, div_pow, one_pow, div_sub_div _ _ h1.ne' h2.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma kappa7 (S : Finset ℕ) (hS : ∀ p ∈ S, 7 ≤ p) :
    ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ^ 2 ≤ 1 / 5 := by
  set N := max 6 (S.sup id)
  have hsub : S ⊆ Icc 7 N := fun p hp ↦ mem_Icc.mpr ⟨hS p hp, le_trans (le_sup (f := id) hp)
    (le_max_right _ _)⟩
  have hN6 : 6 ≤ N := le_max_left _ _
  have hN : (6 : ℝ) ≤ N := by exact_mod_cast hN6
  calc ∑ p ∈ S, (1 / ((p : ℝ) - 1)) ^ 2 ≤ ∑ m ∈ Icc 7 N, (1 / ((m : ℝ) - 1)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ 1 / 5 - 1 / ((N : ℝ) - 1) := sum_Icc7_inv_sq_le N hN6
    _ ≤ 1 / 5 := by
        have : (0 : ℝ) < N - 1 := by linarith
        have : 0 < 1 / ((N : ℝ) - 1) := by positivity
        linarith

/-- The three-form weights dominate the convolution `Σ_{d ∣ l} (τ(d)/φ(d)) (1/φ(l/d))`. -/
lemma conv_le_g3 (a c X W E : ℕ) (hE : 30 ∣ E) (hW : 1 ≤ W) {l : ℕ} (hl : l ∣ P W E) :
    ∑ d ∈ l.divisors, ((d.divisors.card : ℝ) / d.totient) * (1 / ((l / d).totient : ℝ)) ≤
      SelbergSieve.selbergTerms (sieve3 a c X W E hE hW).toBoundingSieve l := by
  have hsq : Squarefree l := (P_squarefree W E).squarefree_of_dvd hl
  rw [Erdos456Sieve3.conv_eq hsq, SelbergSieve.selbergTerms_apply, totient_eq_prod hsq, sieve3_nu,
    nu3, ArithmeticFunction.prodPrimeFactors_apply hsq.ne_zero, ← prod_mul_distrib,
    show (3 : ℝ) ^ l.primeFactors.card = ∏ _p ∈ l.primeFactors, (3 : ℝ) from (prod_const _).symm,
    ← prod_div_distrib]
  apply prod_le_prod₀
  · intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  · intro p hp
    have hpP : p ∈ siftPrimes W E := by
      rw [← primeFactors_P]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans hl, P_ne_zero W E⟩
    have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast sifting_prime_ge_seven hE hpP
    have hnup : (ArithmeticFunction.prodPrimeFactors fun p : ℕ ↦ (3 : ℝ) / p) p = 3 / p :=
      nu3_prime (Nat.prime_of_mem_primeFactors hp)
    rw [hnup]
    have h1 : (0 : ℝ) < p - 1 := by linarith
    have h2 : (0 : ℝ) < p - 3 := by linarith
    have h3 : (1 : ℝ) - 3 / p = (p - 3) / p := by field_simp
    rw [h3, one_div_div, show (3 : ℝ) / p * (p / (p - 3)) = 3 / (p - 3) by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) h2 (by linarith)

end Erdos456ThreeForm


namespace Erdos456ThreeForm

open Finset Erdos456TwoForm

lemma sq_le_iff6 {l W : ℕ} : ((l : ℝ) ^ 2 ≤ (W : ℝ) ^ 6) ↔ l ≤ W ^ 2 * W := by
  rw [show (W : ℝ) ^ 6 = ((W : ℝ) ^ 3) ^ 2 by ring,
    pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num),
    show W ^ 2 * W = W ^ 3 by ring]
  exact_mod_cast Iff.rfl

/-- The three-form bounding sum is at least `(2/5)(log W / F(E))³`. -/
lemma boundingSum3_ge (a c X W E : ℕ) (hE : 30 ∣ E) (hE0 : E ≠ 0) (hW : 1 ≤ W) :
    (2 / 5) * (Real.log W / F E) ^ 3 ≤ SelbergSieve.selbergBoundingSum (sieve3 a c X W E hE hW) := by
  have h6 : 6 ∣ E := (by norm_num : 6 ∣ 30).trans hE
  set A : ℕ → ℝ := fun d ↦ (d.divisors.card : ℝ) / d.totient with hAdef
  set B : ℕ → ℝ := fun d ↦ 1 / (d.totient : ℝ) with hBdef
  have hP5 : ∀ p ∈ (P W E).primeFactors, 5 ≤ p := fun p hp ↦
    sifting_prime_ge_five h6 (by rwa [primeFactors_P] at hp)
  have hP7 : ∀ p ∈ (P W E).primeFactors, 7 ≤ p := fun p hp ↦
    sifting_prime_ge_seven hE (by rwa [primeFactors_P] at hp)
  have hmix := Erdos456Sieve3.mixed_main_term_bound (P W E) (W ^ 2) W A B
    (SelbergSieve.selbergTerms (sieve3 a c X W E hE hW).toBoundingSieve)
    (fun p ↦ 2 / ((p : ℝ) - 1)) (fun p ↦ 1 / ((p : ℝ) - 1))
    (fun a ↦ by simp only [hAdef]; positivity) (fun c ↦ by simp only [hBdef]; positivity)
    (fun p hp ↦ by
      have : (7 : ℝ) ≤ p := by exact_mod_cast hP7 p hp
      have : (0 : ℝ) < p - 1 := by linarith
      positivity)
    (fun p hp ↦ by
      have : (7 : ℝ) ≤ p := by exact_mod_cast hP7 p hp
      have : (0 : ℝ) < p - 1 := by linarith
      positivity)
    (fun l hl ↦ conv_le_g3 a c X W E hE hW (Nat.dvd_of_mem_divisors hl))
    (fun p hp ↦ Erdos456Sieve3.sum_multiples_tau_le (P W E) (W ^ 2) p (P_squarefree W E)
      (Nat.prime_of_mem_primeFactors hp))
    (fun p hp ↦ by
      have := Erdos456Sieve.sum_multiples_le (P W E) W p (P_squarefree W E)
        (Nat.prime_of_mem_primeFactors hp)
      simpa [Erdos456Sieve.oneSum, Erdos456Sieve.divUpTo, Erdos456Sieve3.divUpTo, hBdef] using this)
  -- `Σ α β ≤ 2/5`.
  have hk := kappa7 (P W E).primeFactors hP7
  have hab : ∑ p ∈ (P W E).primeFactors, 2 / ((p : ℝ) - 1) * (1 / ((p : ℝ) - 1)) ≤ 2 / 5 := by
    calc _ = 2 * ∑ p ∈ (P W E).primeFactors, (1 / ((p : ℝ) - 1)) ^ 2 := by
          rw [mul_sum]; apply sum_congr rfl; intro p _; ring
      _ ≤ 2 / 5 := by linarith
  -- The two-form sum dominates `(2/3) S₁²`, and `S₁ ≥ log W / F(E)`.
  have hA := Erdos456Sieve.main_term_bound_two_thirds (P W E) W (P_squarefree W E) hP5 A
    (fun l _ ↦ le_refl _)
  have hone := oneSum_ge W E hW hE0
  have hS1nn : 0 ≤ Real.log W / F E := by
    have := F_pos hE0
    have : 0 ≤ Real.log W := Real.log_nonneg (by exact_mod_cast hW)
    positivity
  have hSA : (2 / 3) * (Real.log W / F E) ^ 2 ≤ ∑ a ∈ Erdos456Sieve3.divUpTo (P W E) (W ^ 2), A a := by
    calc (2 / 3) * (Real.log W / F E) ^ 2 ≤ (2 / 3) * Erdos456Sieve.oneSum (P W E) W ^ 2 := by
          gcongr
      _ ≤ _ := hA
  have hSB : Real.log W / F E ≤ ∑ c ∈ Erdos456Sieve3.divUpTo (P W E) W, B c := hone
  have hSAnn : 0 ≤ (2 / 3) * (Real.log W / F E) ^ 2 := by positivity
  have hprod : (2 / 3) * (Real.log W / F E) ^ 2 * (Real.log W / F E) ≤
      (∑ a ∈ Erdos456Sieve3.divUpTo (P W E) (W ^ 2), A a) *
        (∑ c ∈ Erdos456Sieve3.divUpTo (P W E) W, B c) :=
    mul_le_mul hSA hSB hS1nn (hSAnn.trans hSA)
  have hbs : ∑ l ∈ (P W E).divisors.filter (· ≤ W ^ 2 * W),
      SelbergSieve.selbergTerms (sieve3 a c X W E hE hW).toBoundingSieve l =
      SelbergSieve.selbergBoundingSum (sieve3 a c X W E hE hW) := by
    unfold SelbergSieve.selbergBoundingSum
    rw [sum_filter]
    apply sum_congr rfl
    intro l _
    simp only [sieve3]
    congr 1
    apply propext
    push_cast
    exact sq_le_iff6.symm
  rw [← hbs]
  have hpos : 0 ≤ (∑ a ∈ Erdos456Sieve3.divUpTo (P W E) (W ^ 2), A a) *
        (∑ c ∈ Erdos456Sieve3.divUpTo (P W E) W, B c) := (hSAnn.trans hSA |>.trans le_rfl) |>
      fun h ↦ mul_nonneg h (hS1nn.trans hSB)
  nlinarith [hmix, hab, hprod]

/-- **Three-form upper bound.** For `1 ≤ a < c`, `E` a nonzero multiple of `30 a c (c - a)` and
`W ≥ 2`: `#{x < X : x, a x + 1, c x + 1 all prime} ≤ (5/2) F(E)³ X/(log W)³ + W⁶(1 + log W⁶)⁹ + W`. -/
theorem three_form_bound (a c X W E : ℕ) (hE : 30 ∣ E) (hE0 : E ≠ 0)
    (hEac : a * c * (c - a) ∣ E) (ha : 1 ≤ a) (hac : a < c) (hW : 2 ≤ W) :
    (((range X).filter (fun x ↦ x.Prime ∧ (a * x + 1).Prime ∧ (c * x + 1).Prime)).card : ℝ) ≤
      (5 / 2) * F E ^ 3 * X / Real.log W ^ 3 +
        (W : ℝ) ^ 6 * (1 + Real.log ((W : ℝ) ^ 6)) ^ 9 + (W + 1) := by
  classical
  have hW1 : 1 ≤ W := by omega
  set s := sieve3 a c X W E hE hW1 with hs
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlog : 0 < Real.log W := Real.log_pos (by linarith)
  have hF := F_pos hE0
  have hS := boundingSum3_ge a c X W E hE hE0 hW1
  rw [← hs] at hS
  have hSpos : 0 < SelbergSieve.selbergBoundingSum s := lt_of_lt_of_le (by positivity) hS
  have hmain : (X : ℝ) / SelbergSieve.selbergBoundingSum s ≤ (5 / 2) * F E ^ 3 * X / Real.log W ^ 3 := by
    calc (X : ℝ) / SelbergSieve.selbergBoundingSum s ≤ X / ((2 / 5) * (Real.log W / F E) ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = (5 / 2) * F E ^ 3 * X / Real.log W ^ 3 := by field_simp
  have hy : (1 : ℝ) ≤ (W : ℝ) ^ 6 := one_le_pow₀ (by linarith)
  have herr : (∑ d ∈ (P W E).divisors, if (d : ℝ) ≤ (W : ℝ) ^ 6 then
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0) ≤
      (W : ℝ) ^ 6 * (1 + Real.log ((W : ℝ) ^ 6)) ^ 9 := by
    calc _ ≤ ∑ d ∈ (P W E).divisors, if (d : ℝ) ≤ (W : ℝ) ^ 6 then
            ((9 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors d else 0 := by
          apply sum_le_sum
          intro d hd
          split_ifs
          · have hr := rem3_le a c X W E hE hW1 ha hac hEac (Nat.dvd_of_mem_divisors hd)
            rw [← omega_eq_card] at hr
            calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
                  |BoundingSieve.rem (s := s.toBoundingSieve) d|
                ≤ 3 ^ ArithmeticFunction.cardDistinctFactors d *
                    3 ^ ArithmeticFunction.cardDistinctFactors d := by gcongr
              _ = ((9 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors d := by
                  rw [← mul_pow]; norm_num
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
      (((range X).filter (fun n ↦ Nat.Coprime (P W E) (n * (a * n + 1) * (c * n + 1)))).card : ℝ) := by
    simp only [BoundingSieve.siftedSum, hs, sieve3]
    rw [sum_image (fun m hm n hn h ↦ f3_injOn a c X ha (by omega) hm hn h), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
  have hcount : ((range X).filter (fun x ↦ x.Prime ∧ (a * x + 1).Prime ∧ (c * x + 1).Prime)).card ≤
      (W + 1) + ((range X).filter (fun n ↦ Nat.Coprime (P W E) (n * (a * n + 1) * (c * n + 1)))).card := by
    calc _ ≤ ((range X).filter (fun n ↦ n ≤ W) ∪
            (range X).filter (fun n ↦ Nat.Coprime (P W E) (n * (a * n + 1) * (c * n + 1)))).card := by
          apply card_le_card
          intro n hn
          simp only [mem_filter, mem_union] at hn ⊢
          by_cases hnW : n ≤ W
          · exact Or.inl ⟨hn.1, hnW⟩
          · right
            refine ⟨hn.1, Nat.Coprime.mul_right (Nat.Coprime.mul_right
              (hcop _ hn.2.1 (by omega)) (hcop _ hn.2.2.1 ?_)) (hcop _ hn.2.2.2 ?_)⟩
            · nlinarith
            · nlinarith
      _ ≤ ((range X).filter (fun n ↦ n ≤ W)).card +
            ((range X).filter (fun n ↦ Nat.Coprime (P W E) (n * (a * n + 1) * (c * n + 1)))).card :=
          card_union_le _ _
      _ ≤ _ := by
          apply Nat.add_le_add_right
          calc ((range X).filter (fun n ↦ n ≤ W)).card ≤ (range (W + 1)).card := by
                apply card_le_card
                intro n hn
                simp only [mem_filter, mem_range] at hn ⊢
                omega
            _ = W + 1 := card_range (W + 1)
  have hcountR : (((range X).filter (fun x ↦ x.Prime ∧ (a * x + 1).Prime ∧ (c * x + 1).Prime)).card : ℝ) ≤
      (W + 1) + BoundingSieve.siftedSum (s := s.toBoundingSieve) := by
    rw [hsift]; exact_mod_cast hcount
  have hX : BoundingSieve.totalMass (self := s.toBoundingSieve) = X := rfl
  have hlev : SelbergSieve.level (self := s) = (W : ℝ) ^ 6 := rfl
  have hP : BoundingSieve.prodPrimes (self := s.toBoundingSieve) = P W E := rfl
  rw [hX, hlev, hP] at hsel
  linarith [hsel, herr, hmain, hcountR]

end Erdos456ThreeForm



-- ===== The sieve for x (c x + 1): primes Q with c Q + 1 also prime

namespace Erdos456XForm

open Finset Erdos456TwoForm

noncomputable def sieveX (c X W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) : SelbergSieve where
  support := (range X).image (fun n ↦ n * (c * n + 1))
  prodPrimes := P W E
  prodPrimes_squarefree := P_squarefree W E
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := X
  nu := nu2
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := (sieve 1 2 X W E hE hW).nu_pos_of_prime
  nu_lt_one_of_prime := (sieve 1 2 X W E hE hW).nu_lt_one_of_prime
  level := (W : ℝ) ^ 4
  one_le_level := (sieve 1 2 X W E hE hW).one_le_level

/-- The bounding sum only sees `ν`, the sifting product and the level. -/
lemma boundingSumX_eq (c X W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) :
    SelbergSieve.selbergBoundingSum (sieveX c X W E hE hW) =
      SelbergSieve.selbergBoundingSum (sieve 1 2 X W E hE hW) := rfl

lemma fX_injOn (c X : ℕ) (hc : 1 ≤ c) :
    Set.InjOn (fun n ↦ n * (c * n + 1)) (range X : Set ℕ) := by
  intro m _ n _ hmn
  simp only at hmn
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have : m * (c * m + 1) < n * (c * n + 1) := Nat.mul_lt_mul'' h (by nlinarith)
    omega
  · have : n * (c * n + 1) < m * (c * m + 1) := Nat.mul_lt_mul'' h (by nlinarith)
    omega

lemma remX_le (c X W E : ℕ) (hE : 6 ∣ E) (hW : 1 ≤ W) (hc : 1 ≤ c) (hEc : c ∣ E)
    {d : ℕ} (hd : d ∣ P W E) :
    |BoundingSieve.rem (s := (sieveX c X W E hE hW).toBoundingSieve) d| ≤
      (2 : ℝ) ^ d.primeFactors.card := by
  classical
  have hsq : Squarefree d := (P_squarefree W E).squarefree_of_dvd hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
  have hgood : ∀ p, p.Prime → p ∣ d → ¬ p ∣ c := by
    intro p hp hpd hpc
    have hpS : p ∈ siftPrimes W E := by
      rw [← primeFactors_P]; exact Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, P_ne_zero W E⟩
    exact (mem_filter.mp hpS).2.2 (hpc.trans hEc)
  have hR := Erdos456SieveX.card_rrootsX_squarefree c d hsq hgood
  have happrox := Erdos456SieveX.count_approxX c d X hd0
  rw [hR] at happrox
  have hmult : BoundingSieve.multSum (s := (sieveX c X W E hE hW).toBoundingSieve) d =
      (((range X).filter (fun n ↦ d ∣ n * (c * n + 1))).card : ℝ) := by
    simp only [BoundingSieve.multSum, sieveX]
    rw [sum_image (fun m hm n hn h ↦ fX_injOn c X hc hm hn h), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
  simp only [BoundingSieve.rem]
  rw [hmult]
  simp only [sieveX]
  rw [nu2_apply_of_squarefree hsq]
  convert happrox using 2 <;> push_cast <;> ring

/-- **D2: the `(x, c x + 1)` sieve.** For `c ≥ 1`, `E` a nonzero multiple of `6 c` and `W ≥ 2`:
`#{x < X : x and c x + 1 prime} ≤ (3/2) F(E)² X / (log W)² + W⁴ (1 + log W⁴)⁶ + W + 1`. -/
theorem x_form_bound (c X W E : ℕ) (hE : 6 ∣ E) (hE0 : E ≠ 0) (hEc : c ∣ E) (hc : 1 ≤ c)
    (hW : 2 ≤ W) :
    (((range X).filter (fun x ↦ x.Prime ∧ (c * x + 1).Prime)).card : ℝ) ≤
      (3 / 2) * F E ^ 2 * X / Real.log W ^ 2 +
        (W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 + (W + 1) := by
  classical
  have hW1 : 1 ≤ W := by omega
  set s := sieveX c X W E hE hW1 with hs
  have hWR : (2 : ℝ) ≤ W := by exact_mod_cast hW
  have hlog : 0 < Real.log W := Real.log_pos (by linarith)
  have hF := F_pos hE0
  have hone := oneSum_ge W E hW1 hE0
  have hq0 : 0 ≤ Real.log W / F E := by positivity
  have hS : (2 / 3) * (Real.log W / F E) ^ 2 ≤ SelbergSieve.selbergBoundingSum s := by
    rw [hs, boundingSumX_eq]
    refine le_trans ?_ (boundingSum_ge 1 2 X W E hE hW1)
    gcongr
  have hSpos : 0 < SelbergSieve.selbergBoundingSum s := lt_of_lt_of_le (by positivity) hS
  have hmain : (X : ℝ) / SelbergSieve.selbergBoundingSum s ≤ (3 / 2) * F E ^ 2 * X / Real.log W ^ 2 := by
    calc (X : ℝ) / SelbergSieve.selbergBoundingSum s ≤ X / ((2 / 3) * (Real.log W / F E) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hS
      _ = (3 / 2) * F E ^ 2 * X / Real.log W ^ 2 := by field_simp
  have hy : (1 : ℝ) ≤ (W : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have herr : (∑ d ∈ (P W E).divisors, if (d : ℝ) ≤ (W : ℝ) ^ 4 then
        (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
          |BoundingSieve.rem (s := s.toBoundingSieve) d| else 0) ≤
      (W : ℝ) ^ 4 * (1 + Real.log ((W : ℝ) ^ 4)) ^ 6 := by
    calc _ ≤ ∑ d ∈ (P W E).divisors, if (d : ℝ) ≤ (W : ℝ) ^ 4 then
            ((6 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors d else 0 := by
          apply sum_le_sum
          intro d hd
          split_ifs
          · have hr := remX_le c X W E hE hW1 hc hEc (Nat.dvd_of_mem_divisors hd)
            rw [← omega_eq_card] at hr
            calc (3 : ℝ) ^ ArithmeticFunction.cardDistinctFactors d *
                  |BoundingSieve.rem (s := s.toBoundingSieve) d|
                ≤ 3 ^ ArithmeticFunction.cardDistinctFactors d *
                    2 ^ ArithmeticFunction.cardDistinctFactors d := by gcongr
              _ = ((6 : ℕ) : ℝ) ^ ArithmeticFunction.cardDistinctFactors d := by
                  rw [← mul_pow]; norm_num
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
      (((range X).filter (fun n ↦ Nat.Coprime (P W E) (n * (c * n + 1)))).card : ℝ) := by
    simp only [BoundingSieve.siftedSum, hs, sieveX]
    rw [sum_image (fun m hm n hn h ↦ fX_injOn c X hc hm hn h), ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
  have hcount : ((range X).filter (fun x ↦ x.Prime ∧ (c * x + 1).Prime)).card ≤
      (W + 1) + ((range X).filter (fun n ↦ Nat.Coprime (P W E) (n * (c * n + 1)))).card := by
    calc _ ≤ ((range X).filter (fun n ↦ n ≤ W) ∪
            (range X).filter (fun n ↦ Nat.Coprime (P W E) (n * (c * n + 1)))).card := by
          apply card_le_card
          intro n hn
          simp only [mem_filter, mem_union] at hn ⊢
          by_cases hnW : n ≤ W
          · exact Or.inl ⟨hn.1, hnW⟩
          · right
            exact ⟨hn.1, Nat.Coprime.mul_right (hcop _ hn.2.1 (by omega)) (hcop _ hn.2.2 (by nlinarith))⟩
      _ ≤ ((range X).filter (fun n ↦ n ≤ W)).card +
            ((range X).filter (fun n ↦ Nat.Coprime (P W E) (n * (c * n + 1)))).card :=
          card_union_le _ _
      _ ≤ _ := by
          apply Nat.add_le_add_right
          calc ((range X).filter (fun n ↦ n ≤ W)).card ≤ (range (W + 1)).card := by
                apply card_le_card
                intro n hn
                simp only [mem_filter, mem_range] at hn ⊢
                omega
            _ = W + 1 := card_range (W + 1)
  have hcountR : (((range X).filter (fun x ↦ x.Prime ∧ (c * x + 1).Prime)).card : ℝ) ≤
      (W + 1) + BoundingSieve.siftedSum (s := s.toBoundingSieve) := by
    rw [hsift]; exact_mod_cast hcount
  have hX : BoundingSieve.totalMass (self := s.toBoundingSieve) = X := rfl
  have hlev : SelbergSieve.level (self := s) = (W : ℝ) ^ 4 := rfl
  have hP : BoundingSieve.prodPrimes (self := s.toBoundingSieve) = P W E := rfl
  rw [hX, hlev, hP] at hsel
  linarith [hsel, herr, hmain, hcountR]

end Erdos456XForm


-- ===== D5.1: prime-pair reciprocal sums over dyadic blocks

namespace Erdos456XForm

open Finset Erdos456TwoForm

/-- Splitting `(2^a, 2^b]` into dyadic blocks. -/
lemma dyadic_split (f : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p] (a b : ℕ) (hab : a ≤ b) :
    ∑ Q ∈ (Ioc (2 ^ a) (2 ^ b)).filter p, f Q =
      ∑ k ∈ Ico a b, ∑ Q ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter p, f Q := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab, ← ih, ← sum_union]
    · congr 1
      rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.pow_le_pow_right (by norm_num) hab)
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ b))]
    · exact disjoint_filter_filter (Ioc_disjoint_Ioc_of_le le_rfl)

/-- **Block bound.** For `k ≥ 8`, with sieve level `W = 2^(k/8)`:
`Σ_{2^k < Q ≤ 2^(k+1), Q, cQ+1 prime} 1/Q ≤ (9/2) F(E)²/((k/8) log 2)² + R_k / 2^k`. -/
theorem block_bound (c E k : ℕ) (hE : 6 ∣ E) (hE0 : E ≠ 0) (hEc : c ∣ E) (hc : 1 ≤ c)
    (hk : 8 ≤ k) :
    (∑ Q ∈ (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun x ↦ x.Prime ∧ (c * x + 1).Prime),
        (1 / (Q : ℝ))) ≤
      (9 / 2) * F E ^ 2 / (((k / 8 : ℕ) : ℝ) * Real.log 2) ^ 2 +
        (((2 : ℝ) ^ (k / 8)) ^ 4 * (1 + Real.log (((2 : ℝ) ^ (k / 8)) ^ 4)) ^ 6 +
          ((2 : ℝ) ^ (k / 8) + 1)) / 2 ^ k := by
  classical
  set w := k / 8 with hw
  have hw1 : 1 ≤ w := by omega
  have hW : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw1
  have hb := x_form_bound c (2 ^ (k + 1) + 1) (2 ^ w) E hE hE0 hEc hc hW
  set A := (Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun x ↦ x.Prime ∧ (c * x + 1).Prime) with hA
  have hsub : A ⊆ (range (2 ^ (k + 1) + 1)).filter (fun x ↦ x.Prime ∧ (c * x + 1).Prime) := by
    intro x hx
    simp only [hA, mem_filter, mem_Ioc, mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hcard := le_trans (show (A.card : ℝ) ≤ _ from by exact_mod_cast card_le_card hsub) hb
  have hlogW : Real.log ((2 ^ w : ℕ) : ℝ) = w * Real.log 2 := by
    push_cast; rw [Real.log_pow]
  rw [hlogW] at hcard
  push_cast at hcard
  have hpk : (0 : ℝ) < 2 ^ k := by positivity
  have hsum : (∑ Q ∈ A, (1 / (Q : ℝ))) ≤ A.card * (1 / 2 ^ k) := by
    calc _ ≤ ∑ Q ∈ A, (1 / (2 : ℝ) ^ k) := by
          apply sum_le_sum
          intro Q hQ
          simp only [hA, mem_filter, mem_Ioc] at hQ
          have : ((2 ^ k : ℕ) : ℝ) ≤ Q := by exact_mod_cast hQ.1.1.le
          push_cast at this
          exact one_div_le_one_div_of_le hpk this
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 < ((w : ℝ) * Real.log 2) ^ 2 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw1
    positivity
  set D := ((w : ℝ) * Real.log 2) ^ 2 with hDdef
  set R := ((2 : ℝ) ^ w) ^ 4 * (1 + Real.log (((2 : ℝ) ^ w) ^ 4)) ^ 6 + ((2 : ℝ) ^ w + 1)
  have h3 : ((2 : ℝ) ^ (k + 1) + 1) / 2 ^ k ≤ 3 := by
    rw [div_le_iff₀ hpk, pow_succ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hF : 0 ≤ 3 / 2 * F E ^ 2 / D := by positivity
  calc (∑ Q ∈ A, (1 / (Q : ℝ))) ≤ A.card * (1 / 2 ^ k) := hsum
    _ ≤ (3 / 2 * F E ^ 2 * (2 ^ (k + 1) + 1) / D + R) * (1 / 2 ^ k) :=
        mul_le_mul_of_nonneg_right (by linarith [hcard]) (by positivity)
    _ = (3 / 2 * F E ^ 2 / D) * (((2 : ℝ) ^ (k + 1) + 1) / 2 ^ k) + R / 2 ^ k := by ring
    _ ≤ (3 / 2 * F E ^ 2 / D) * 3 + R / 2 ^ k := by gcongr
    _ = _ := by ring

/-- **D5.1, summed.** The prime-pair reciprocal sum over `(2^a, 2^b]` is bounded by the sum of
the block bounds. -/
theorem tail_bound (c E a b : ℕ) (hE : 6 ∣ E) (hE0 : E ≠ 0) (hEc : c ∣ E) (hc : 1 ≤ c)
    (ha : 8 ≤ a) (hab : a ≤ b) :
    (∑ Q ∈ (Ioc (2 ^ a) (2 ^ b)).filter (fun x ↦ x.Prime ∧ (c * x + 1).Prime), (1 / (Q : ℝ))) ≤
      ∑ k ∈ Ico a b, ((9 / 2) * F E ^ 2 / (((k / 8 : ℕ) : ℝ) * Real.log 2) ^ 2 +
        (((2 : ℝ) ^ (k / 8)) ^ 4 * (1 + Real.log (((2 : ℝ) ^ (k / 8)) ^ 4)) ^ 6 +
          ((2 : ℝ) ^ (k / 8) + 1)) / 2 ^ k) := by
  rw [dyadic_split _ _ a b hab]
  apply sum_le_sum
  intro k hk
  exact block_bound c E k hE hE0 hEc hc (by simp only [mem_Ico] at hk; omega)

end Erdos456XForm



/-! Mertens-type bound M1: `Σ_{p ≤ n} (log p)/p ≤ log n + log 4`. -/

namespace Erdos456Mertens

open Finset Real Nat

lemma prod_prime_pow_dvd (S : Finset ℕ) (e : ℕ → ℕ) (N : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (h : ∀ p ∈ S, p ^ (e p) ∣ N) : (∏ p ∈ S, p ^ (e p)) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [prod_insert has]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · apply Nat.Coprime.prod_right
      intro q hq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hS a (mem_insert_self _ _))
        (hS q (mem_insert_of_mem hq))).mpr (by rintro rfl; exact has hq))
    · exact h a (mem_insert_self a s)
    · exact ih (fun p hp ↦ hS p (mem_insert_of_mem hp)) (fun p hp ↦ h p (mem_insert_of_mem hp))

/-- `∏_{p ≤ n} p^{⌊n/p⌋}` divides `n!`. -/
lemma prod_pow_dvd_factorial (n : ℕ) : (∏ p ∈ primesLE n, p ^ (n / p)) ∣ n ! := by
  apply prod_prime_pow_dvd _ _ _ (fun p hp ↦ (mem_primesLE.mp hp).2)
  intro p hp
  have hpp : p.Prime := (mem_primesLE.mp hp).2
  rw [hpp.pow_dvd_iff_le_factorization (factorial_ne_zero n)]
  rw [factorization_factorial hpp (b := Nat.log p n + 1) (by omega)]
  rcases Nat.lt_or_ge n p with h | h
  · rw [Nat.div_eq_of_lt h]; exact Nat.zero_le _
  · have h1 : 1 ∈ Ico 1 (Nat.log p n + 1) := by
      simp only [mem_Ico]
      exact ⟨le_rfl, by have := Nat.log_pos hpp.one_lt h; omega⟩
    calc n / p = n / p ^ 1 := by rw [pow_one]
      _ ≤ ∑ i ∈ Ico 1 (Nat.log p n + 1), n / p ^ i :=
          single_le_sum (f := fun i ↦ n / p ^ i) (fun _ _ ↦ Nat.zero_le _) h1

/-- **M1.** `Σ_{p ≤ n} (log p)/p ≤ log n + log 4` for `n ≥ 1`. -/
theorem sum_log_div_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- `Σ ⌊n/p⌋ log p ≤ log n!`.
  have h1 : ∑ p ∈ primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log (n ! : ℝ) := by
    have hle := Nat.le_of_dvd (factorial_pos n) (prod_pow_dvd_factorial n)
    have hpos : (0 : ℝ) < ((∏ p ∈ primesLE n, p ^ (n / p) : ℕ) : ℝ) := by
      have : 0 < ∏ p ∈ primesLE n, p ^ (n / p) :=
        prod_pos (fun p hp ↦ pow_pos (mem_primesLE.mp hp).2.pos _)
      exact_mod_cast this
    calc ∑ p ∈ primesLE n, ((n / p : ℕ) : ℝ) * Real.log p
        = Real.log ((∏ p ∈ primesLE n, p ^ (n / p) : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          · apply sum_congr rfl
            intro p _
            rw [Nat.cast_pow, Real.log_pow]
          · intro p hp
            have := (mem_primesLE.mp hp).2.pos
            positivity
      _ ≤ Real.log (n ! : ℝ) := Real.log_le_log hpos (by exact_mod_cast hle)
  -- `log n! ≤ n log n`.
  have h2 : Real.log (n ! : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast factorial_pos n)
    exact_mod_cast factorial_le_pow n
  -- `n/p - 1 ≤ ⌊n/p⌋`.
  have h3 : ∀ p ∈ primesLE n, ((n : ℝ) / p - 1) * Real.log p ≤ ((n / p : ℕ) : ℝ) * Real.log p := by
    intro p hp
    have hpp := (mem_primesLE.mp hp).2
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
    have hd := Nat.div_add_mod n p
    have hm := Nat.mod_lt n hpp.pos
    rw [div_sub_one hpR.ne', div_le_iff₀ hpR]
    have : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast hd.symm
    have : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hm
    nlinarith
  have htheta : ∑ p ∈ primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by linarith)
  have hsum : ∑ p ∈ primesLE n, ((n : ℝ) / p - 1) * Real.log p =
      n * ∑ p ∈ primesLE n, Real.log p / p - ∑ p ∈ primesLE n, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have hpR : (0 : ℝ) < p := by exact_mod_cast (mem_primesLE.mp hp).2.pos
    field_simp
  have hkey : n * ∑ p ∈ primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    have := sum_le_sum h3
    rw [hsum] at this
    nlinarith
  exact le_of_mul_le_mul_left hkey hn0

/-- `A(n) = Σ_{p ≤ n} (log p)/p`. -/
noncomputable def A (n : ℕ) : ℝ := ∑ p ∈ primesLE n, Real.log p / p
/-- `S(n) = Σ_{p ≤ n} 1/p`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ primesLE n, (1 : ℝ) / p

lemma sum_primesLE_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ primesLE (n + 1), f p = ∑ p ∈ primesLE n, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  classical
  have h : ∀ m, ∑ p ∈ primesLE m, f p = ∑ k ∈ range (m + 1), if k.Prime then f k else 0 := by
    intro m
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext k
    simp only [mem_primesLE, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [h, h, sum_range_succ]

lemma S_succ (n : ℕ) (hn : 2 ≤ n) :
    S (n + 1) - S n = (A (n + 1) - A n) / Real.log (n + 1 : ℕ) := by
  unfold S A
  rw [sum_primesLE_succ, sum_primesLE_succ]
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    apply ne_of_gt; apply Real.log_pos; exact_mod_cast (by omega : 1 < n + 1)
  split_ifs
  · push_cast at hlog ⊢
    field_simp
    ring
  · simp

/-- `log y - log x ≥ (y - x)/y` for `0 < x ≤ y`, in the form used for the telescoping. -/
lemma one_sub_log_div_le {N : ℕ} (hN : 2 ≤ N) :
    1 - Real.log N / Real.log (N + 1 : ℕ) ≤
      Real.log (Real.log (N + 1 : ℕ)) - Real.log (Real.log N) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hx : 0 < Real.log N := Real.log_pos hN1
  have hxy : Real.log N ≤ Real.log (N + 1 : ℕ) := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hy : 0 < Real.log (N + 1 : ℕ) := lt_of_lt_of_le hx hxy
  rw [← Real.log_div hy.ne' hx.ne']
  have := Real.one_sub_inv_le_log_of_pos (x := Real.log (N + 1 : ℕ) / Real.log N) (by positivity)
  rw [inv_div] at this
  linarith

/-- The summation-by-parts invariant. -/
lemma S_le_aux (N : ℕ) (hN : 2 ≤ N) :
    S N ≤ A N / Real.log N + (Real.log (Real.log N) - Real.log (Real.log 2)) +
      Real.log 4 * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have hP2 : primesLE 2 = {2} := by decide
    have hS : S 2 = 1 / 2 := by
      unfold S; rw [hP2, sum_singleton]; norm_num
    have hA : A 2 = Real.log 2 / 2 := by
      unfold A; rw [hP2, sum_singleton]; norm_num
    rw [hS, hA]
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    push_cast
    field_simp
    ring_nf
    linarith
  | succ N hN ih =>
    have hstep := S_succ N hN
    have hAN := sum_log_div_le N (by omega)
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hx : 0 < Real.log N := Real.log_pos hN1
    have hxy : Real.log N ≤ Real.log (N + 1 : ℕ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hy : 0 < Real.log (N + 1 : ℕ) := lt_of_lt_of_le hx hxy
    have htel := one_sub_log_div_le hN
    have hcoef : 0 ≤ 1 / Real.log N - 1 / Real.log (N + 1 : ℕ) := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hx hxy
    -- `A(N) (1/log N - 1/log(N+1)) ≤ (log N + log 4)(1/log N - 1/log(N+1))`.
    have hAcoef : A N * (1 / Real.log N - 1 / Real.log (N + 1 : ℕ)) ≤
        (Real.log N + Real.log 4) * (1 / Real.log N - 1 / Real.log (N + 1 : ℕ)) :=
      mul_le_mul_of_nonneg_right (by unfold A; exact hAN) hcoef
    have hexp : (Real.log N + Real.log 4) * (1 / Real.log N - 1 / Real.log (N + 1 : ℕ)) =
        (1 - Real.log N / Real.log (N + 1 : ℕ)) +
          Real.log 4 * (1 / Real.log N - 1 / Real.log (N + 1 : ℕ)) := by
      field_simp
      try ring
    have hS1 : S (N + 1) = S N + (A (N + 1) - A N) / Real.log (N + 1 : ℕ) := by linarith
    have hsplit : (A (N + 1) - A N) / Real.log (N + 1 : ℕ) =
        A (N + 1) / Real.log (N + 1 : ℕ) - A N / Real.log N +
          A N * (1 / Real.log N - 1 / Real.log (N + 1 : ℕ)) := by
      field_simp
      try ring
    push_cast at *
    nlinarith [hS1, hsplit, ih, hAcoef, hexp, htel]

/-- **M2.** `Σ_{p ≤ N} 1/p ≤ log log N + C` with `C = 1 + 2 log 4 / log 2 - log log 2`. -/
theorem S_le (N : ℕ) (hN : 2 ≤ N) :
    S N ≤ Real.log (Real.log N) + (1 + 2 * Real.log 4 / Real.log 2 - Real.log (Real.log 2)) := by
  have h := S_le_aux N hN
  have hAN := sum_log_div_le N (by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hx : 0 < Real.log N := Real.log_pos hN1
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hle2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hA1 : A N / Real.log N ≤ 1 + Real.log 4 / Real.log 2 := by
    rw [div_le_iff₀ hx]
    have : Real.log 4 / Real.log 2 * Real.log N ≥ Real.log 4 := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ h2]; nlinarith
    unfold A; linarith
  have hinv : 0 ≤ 1 / Real.log N := by positivity
  have : Real.log 4 * (1 / Real.log 2 - 1 / Real.log N) ≤ Real.log 4 / Real.log 2 := by
    have : Real.log 4 * (1 / Real.log 2) = Real.log 4 / Real.log 2 := by ring
    nlinarith
  have e : 2 * Real.log 4 / Real.log 2 = 2 * (Real.log 4 / Real.log 2) := by ring
  linarith

end Erdos456Mertens


namespace Erdos456Mertens

open Finset Real Nat

/-- `Σ_{n ≤ N} 1/n ≤ ∏_{p ≤ N} Σ_{k ≤ N} (1/p)^k`. -/
lemma harmonic_le_prod (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / n ≤ ∏ p ∈ primesLE N, ∑ k ∈ range (N + 1), ((1 : ℝ) / p) ^ k := by
  classical
  rw [prod_sum]
  set S := primesLE N
  let fac : ℕ → ((p : ℕ) → p ∈ S → ℕ) := fun n p _ ↦ padicValNat p n
  have hval : ∀ n ∈ Icc 1 N, (1 : ℝ) / n = ∏ x ∈ S.attach, ((1 : ℝ) / x.1) ^ (fac n x.1 x.2) := by
    intro n hn
    simp only [mem_Icc] at hn
    have hprod := Nat.prod_pow_prime_padicValNat n (by omega) (N + 1) (by omega)
    rw [prod_attach (s := S) (f := fun p ↦ ((1 : ℝ) / p) ^ padicValNat p n)]
    simp only [one_div, inv_pow]
    rw [prod_inv_distrib]
    congr 1
    have : S = (range (N + 1)).filter Nat.Prime := rfl
    rw [this]
    exact_mod_cast hprod.symm
  have hinj : Set.InjOn fac (Icc 1 N : Set ℕ) := by
    intro m hm n hn h
    simp only [coe_Icc, Set.mem_Icc] at hm hn
    have hm' := Nat.prod_pow_prime_padicValNat m (by omega) (N + 1) (by omega)
    have hn' := Nat.prod_pow_prime_padicValNat n (by omega) (N + 1) (by omega)
    rw [← hm', ← hn']
    apply prod_congr rfl
    intro p hp
    have hpS : p ∈ S := hp
    have := congrFun (congrFun h p) hpS
    simp only [fac] at this
    rw [this]
  have hmaps : ∀ n ∈ Icc 1 N, fac n ∈ S.pi (fun _ ↦ range (N + 1)) := by
    intro n hn
    simp only [mem_Icc] at hn
    rw [mem_pi]
    intro p hp
    simp only [fac, mem_range]
    have hpp : p.Prime := (mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hpp⟩
    have h1 : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : padicValNat p n < p ^ padicValNat p n := Nat.lt_pow_self hpp.one_lt
    omega
  calc ∑ n ∈ Icc 1 N, (1 : ℝ) / n
      = ∑ g ∈ (Icc 1 N).image fac, ∏ x ∈ S.attach, ((1 : ℝ) / x.1) ^ (g x.1 x.2) := by
        rw [sum_image hinj]
        exact sum_congr rfl hval
    _ ≤ ∑ g ∈ S.pi (fun _ ↦ range (N + 1)), ∏ x ∈ S.attach, ((1 : ℝ) / x.1) ^ (g x.1 x.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro g hg
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hg
          exact hmaps n hn
        · intro g _ _
          exact prod_nonneg (fun x _ ↦ by positivity)

/-- `Σ_{k ≤ N} (1/p)^k ≤ 1/(1 - 1/p)` for `p ≥ 2`. -/
lemma geom_le {p : ℕ} (hp : 2 ≤ p) (N : ℕ) :
    ∑ k ∈ range (N + 1), ((1 : ℝ) / p) ^ k ≤ 1 / (1 - 1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hr1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N + 1) hr0 hr1
  simpa using this

/-- `-log(1 - x) ≤ x + 2x²` for `0 ≤ x ≤ 1/2`. -/
lemma neg_log_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.log (1 / (1 - x)) ≤ x + 2 * x ^ 2 := by
  have h1 : 0 < 1 - x := by linarith
  have := Real.log_le_sub_one_of_pos (x := 1 / (1 - x)) (by positivity)
  have h2 : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp; ring
  have h3 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ h1]; nlinarith
  linarith

lemma sum_inv_sq_primes_le (N : ℕ) : ∑ p ∈ primesLE N, ((1 : ℝ) / p) ^ 2 ≤ 1 := by
  have hsub : primesLE N ⊆ Icc 2 (max N 2) := by
    intro p hp
    have := mem_primesLE.mp hp
    simp only [mem_Icc]
    exact ⟨this.2.two_le, le_max_of_le_left this.1⟩
  have htel : ∀ M : ℕ, 2 ≤ M → ∑ m ∈ Icc 2 M, ((1 : ℝ) / m) ^ 2 ≤ 1 - 1 / M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ M hM ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
      push_cast
      have key : (1 / ((M : ℝ) + 1)) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M : ℝ) + 1) := by
        rw [div_pow, one_pow, div_sub_div _ _ (by linarith) (by linarith),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  calc ∑ p ∈ primesLE N, ((1 : ℝ) / p) ^ 2 ≤ ∑ m ∈ Icc 2 (max N 2), ((1 : ℝ) / m) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ 1 - 1 / (max N 2 : ℕ) := htel _ (le_max_right _ _)
    _ ≤ 1 := by have : (0 : ℝ) ≤ 1 / ((max N 2 : ℕ) : ℝ) := by positivity
                linarith

/-- **M3.** `Σ_{p ≤ N} 1/p ≥ log log (N + 1) - 2` for `N ≥ 1`. -/
theorem S_ge (N : ℕ) (hN : 1 ≤ N) : Real.log (Real.log (N + 1 : ℕ)) - 2 ≤ S N := by
  have hH := harmonic_le_prod N
  have hlogH : Real.log (N + 1 : ℕ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / n := by
    have := log_add_one_le_harmonic N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this ⊢
    simpa [one_div] using this
  have hlog1 : 0 < Real.log (N + 1 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N + 1))
  -- `∏ Σ_k (1/p)^k ≤ ∏ 1/(1 - 1/p)`.
  have hprod : ∏ p ∈ primesLE N, ∑ k ∈ range (N + 1), ((1 : ℝ) / p) ^ k ≤
      ∏ p ∈ primesLE N, 1 / (1 - 1 / (p : ℝ)) :=
    prod_le_prod₀ (fun p _ ↦ sum_nonneg (fun _ _ ↦ by positivity))
      (fun p hp ↦ geom_le (mem_primesLE.mp hp).2.two_le N)
  have hpos : ∀ p ∈ primesLE N, 0 < 1 / (1 - 1 / (p : ℝ)) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    have : (0 : ℝ) < 1 - 1 / p := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  have hlogprod : Real.log (∏ p ∈ primesLE N, 1 / (1 - 1 / (p : ℝ))) =
      ∑ p ∈ primesLE N, Real.log (1 / (1 - 1 / (p : ℝ))) :=
    Real.log_prod (fun p hp ↦ (hpos p hp).ne')
  have hterm : ∀ p ∈ primesLE N, Real.log (1 / (1 - 1 / (p : ℝ))) ≤ 1 / p + 2 * (1 / (p : ℝ)) ^ 2 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    exact neg_log_one_sub_le (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hsq := sum_inv_sq_primes_le N
  have hchain : Real.log (Real.log (N + 1 : ℕ)) ≤
      Real.log (∏ p ∈ primesLE N, 1 / (1 - 1 / (p : ℝ))) := by
    apply Real.log_le_log hlog1
    exact hlogH.trans (hH.trans hprod)
  unfold S
  linarith

end Erdos456Mertens


namespace Erdos456Mertens

open Finset Real Nat

/-- **R1.** `Σ_{s ≤ N} (∏_{p ∣ s} c_p)/s ≤ ∏_{p ≤ N} (1 + c_p/(p-1))` for nonnegative weights. -/
theorem weighted_harmonic_le (N : ℕ) (c : ℕ → ℝ) (hc : ∀ p, 0 ≤ c p) :
    ∑ s ∈ Icc 1 N, (∏ p ∈ s.primeFactors, c p) / s ≤
      ∏ p ∈ primesLE N, (1 + c p / ((p : ℝ) - 1)) := by
  classical
  set S := primesLE N
  let g : ℕ → ℕ → ℝ := fun p k ↦ (if k = 0 then 1 else c p) * ((1 : ℝ) / p) ^ k
  let fac : ℕ → ((p : ℕ) → p ∈ S → ℕ) := fun n p _ ↦ padicValNat p n
  have hval : ∀ n ∈ Icc 1 N, (∏ p ∈ n.primeFactors, c p) / n =
      ∏ x ∈ S.attach, g x.1 (fac n x.1 x.2) := by
    intro n hn
    simp only [mem_Icc] at hn
    have hprod := Nat.prod_pow_prime_padicValNat n (by omega) (N + 1) (by omega)
    rw [prod_attach (s := S) (f := fun p ↦ g p (padicValNat p n))]
    simp only [g]
    rw [prod_mul_distrib]
    have hpf : n.primeFactors = S.filter (fun p ↦ padicValNat p n ≠ 0) := by
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, S, mem_primesLE]
      constructor
      · rintro ⟨hp, hpn, hn0⟩
        have : Fact p.Prime := ⟨hp⟩
        exact ⟨⟨Nat.le_of_dvd (by omega) hpn |>.trans hn.2, hp⟩,
          (dvd_iff_padicValNat_ne_zero hn0).mp hpn⟩
      · rintro ⟨⟨hpN, hp⟩, hv⟩
        have : Fact p.Prime := ⟨hp⟩
        exact ⟨hp, (dvd_iff_padicValNat_ne_zero (by omega)).mpr hv, by omega⟩
    have h1 : ∏ p ∈ S, (if padicValNat p n = 0 then (1 : ℝ) else c p) = ∏ p ∈ n.primeFactors, c p := by
      rw [hpf, prod_filter]
      apply prod_congr rfl
      intro p _
      split_ifs <;> simp_all
    have h2 : ∏ p ∈ S, ((1 : ℝ) / p) ^ padicValNat p n = 1 / n := by
      simp only [one_div, inv_pow]
      rw [prod_inv_distrib]
      congr 1
      have : S = (range (N + 1)).filter Nat.Prime := rfl
      rw [this]
      exact_mod_cast hprod
    rw [h1, h2]
    ring
  have hinj : Set.InjOn fac (Icc 1 N : Set ℕ) := by
    intro m hm n hn h
    simp only [coe_Icc, Set.mem_Icc] at hm hn
    have hm' := Nat.prod_pow_prime_padicValNat m (by omega) (N + 1) (by omega)
    have hn' := Nat.prod_pow_prime_padicValNat n (by omega) (N + 1) (by omega)
    rw [← hm', ← hn']
    apply prod_congr rfl
    intro p hp
    have hpS : p ∈ S := hp
    have := congrFun (congrFun h p) hpS
    simp only [fac] at this
    rw [this]
  have hmaps : ∀ n ∈ Icc 1 N, fac n ∈ S.pi (fun _ ↦ range (N + 1)) := by
    intro n hn
    simp only [mem_Icc] at hn
    rw [mem_pi]
    intro p hp
    simp only [fac, mem_range]
    have hpp : p.Prime := (mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hpp⟩
    have h1 : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : padicValNat p n < p ^ padicValNat p n := Nat.lt_pow_self hpp.one_lt
    omega
  have hg0 : ∀ p k, 0 ≤ g p k := fun p k ↦ by
    simp only [g]; split_ifs
    · positivity
    · exact mul_nonneg (hc p) (by positivity)
  calc ∑ s ∈ Icc 1 N, (∏ p ∈ s.primeFactors, c p) / s
      = ∑ q ∈ (Icc 1 N).image fac, ∏ x ∈ S.attach, g x.1 (q x.1 x.2) := by
        rw [sum_image hinj]
        exact sum_congr rfl hval
    _ ≤ ∑ q ∈ S.pi (fun _ ↦ range (N + 1)), ∏ x ∈ S.attach, g x.1 (q x.1 x.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
          exact hmaps n hn
        · intro q _ _
          exact prod_nonneg (fun x _ ↦ hg0 _ _)
    _ = ∏ p ∈ S, ∑ k ∈ range (N + 1), g p k := (prod_sum S (fun _ ↦ range (N + 1)) g).symm
    _ ≤ ∏ p ∈ S, (1 + c p / ((p : ℝ) - 1)) := by
        apply prod_le_prod₀ (fun p _ ↦ sum_nonneg (fun k _ ↦ hg0 p k))
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
        rw [sum_range_succ']
        have hg0' : g p 0 = 1 := by simp [g]
        have hgk : ∀ k, g p (k + 1) = c p * ((1 : ℝ) / p) ^ (k + 1) := by intro k; simp [g]
        rw [hg0', sum_congr rfl (fun k _ ↦ hgk k), ← mul_sum, add_comm, div_eq_mul_one_div (c p)]
        apply _root_.add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (hc p)
        · -- `Σ_{k < N} (1/p)^{k+1} ≤ 1/(p-1)`
          have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
          have hr1 : (1 : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
          have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0 hr1
          simp only [Nat.Ico_zero_eq_range, pow_zero] at hgeom
          have : ∑ k ∈ range N, ((1 : ℝ) / p) ^ (k + 1) = (1 / p) * ∑ k ∈ range N, ((1 : ℝ) / p) ^ k := by
            rw [mul_sum]; apply sum_congr rfl; intro k _; ring
          rw [this]
          calc (1 / (p : ℝ)) * ∑ k ∈ range N, ((1 : ℝ) / p) ^ k ≤ (1 / p) * (1 / (1 - 1 / p)) :=
                mul_le_mul_of_nonneg_left hgeom hr0
            _ = 1 / ((p : ℝ) - 1) := by field_simp

end Erdos456Mertens


namespace Erdos456Mertens

open Finset Real Nat

/-- `ω_t(s)`: the number of prime factors of `s` that are at most `t`. -/
def omegaLE (t s : ℕ) : ℕ := (s.primeFactors.filter (· ≤ t)).card

/-- `∏_{p ≤ N} (1 - 1/p)^{-1} ≤ e^{S(N) + 2}`. -/
lemma euler_prod_le (N : ℕ) :
    ∏ p ∈ primesLE N, (1 + 1 / ((p : ℝ) - 1)) ≤ Real.exp (S N + 2) := by
  have hpos : ∀ p ∈ primesLE N, 0 < 1 + 1 / ((p : ℝ) - 1) := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  rw [← Real.exp_log (prod_pos hpos), Real.log_prod (fun p hp ↦ (hpos p hp).ne')]
  apply Real.exp_le_exp.mpr
  have hterm : ∀ p ∈ primesLE N, Real.log (1 + 1 / ((p : ℝ) - 1)) ≤ 1 / p + 2 * (1 / (p : ℝ)) ^ 2 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have e : 1 + 1 / ((p : ℝ) - 1) = 1 / (1 - 1 / (p : ℝ)) := by
      rw [one_sub_div hp0, one_div_div]; field_simp; ring
    rw [e]
    exact neg_log_one_sub_le (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum] at hsum
  have := sum_inv_sq_primes_le N
  unfold S
  linarith

/-- **R2 (core).** `Σ_{s ≤ N} z^{ω_t(s)}/s ≤ e^{S(N) + 2} · exp((z - 1) S(min t N))` for `z ≥ 0`. -/
theorem chernoff_core (N t : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ s ∈ Icc 1 N, z ^ omegaLE t s / s ≤
      Real.exp (S N + 2) * Real.exp ((z - 1) * ∑ p ∈ (primesLE N).filter (· ≤ t), (1 : ℝ) / p) := by
  classical
  set c : ℕ → ℝ := fun p ↦ if p ≤ t then z else 1 with hcdef
  have hc : ∀ p, 0 ≤ c p := fun p ↦ by simp only [hcdef]; split_ifs <;> linarith
  have hR1 := weighted_harmonic_le N c hc
  have hlhs : ∀ s, (∏ p ∈ s.primeFactors, c p) = z ^ omegaLE t s := by
    intro s
    simp only [hcdef, omegaLE]
    rw [prod_ite, prod_const_one, mul_one, prod_const]
  simp only [hlhs] at hR1
  refine hR1.trans ?_
  -- factor each term as `(p/(p-1)) (1 + (z-1)/p)` on `p ≤ t`
  have hsplit : ∀ p ∈ primesLE N, 1 + c p / ((p : ℝ) - 1) =
      (1 + 1 / ((p : ℝ) - 1)) * (if p ≤ t then 1 + (z - 1) / p else 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    simp only [hcdef]
    split_ifs
    · field_simp; ring
    · ring
  rw [prod_congr rfl hsplit, prod_mul_distrib]
  have hfac0 : ∀ p ∈ primesLE N, 0 ≤ (if p ≤ t then 1 + (z - 1) / (p : ℝ) else 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    split_ifs
    · have : (z - 1) / (p : ℝ) ≥ -1 / p := by
        apply div_le_div_of_nonneg_right _ (by linarith); linarith
      have : (-1 : ℝ) / p ≥ -1 / 2 := by
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      linarith
    · exact zero_le_one
  apply mul_le_mul (euler_prod_le N) _ (prod_nonneg hfac0) (Real.exp_pos _).le
  rw [← prod_filter, mul_sum, Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have := hfac0 p (mem_filter.mp hp).1
    rwa [if_pos (mem_filter.mp hp).2] at this
  · intro p _
    have := Real.add_one_le_exp ((z - 1) / (p : ℝ))
    rw [show (z - 1) * (1 / (p : ℝ)) = (z - 1) / p by ring]
    linarith

end Erdos456Mertens


namespace Erdos456Mertens

open Finset Real Nat

/-- The Mertens constant from M2. -/
noncomputable def C2 : ℝ := 1 + 2 * Real.log 4 / Real.log 2 - Real.log (Real.log 2)

lemma filter_primesLE {N t : ℕ} (htN : t ≤ N) : (primesLE N).filter (· ≤ t) = primesLE t := by
  ext p
  simp only [mem_filter, mem_primesLE]
  constructor
  · rintro ⟨⟨_, hp⟩, hpt⟩; exact ⟨hpt, hp⟩
  · rintro ⟨hpt, hp⟩; exact ⟨⟨hpt.trans htN, hp⟩, hpt⟩

lemma exp_S_le (N : ℕ) (hN : 2 ≤ N) : Real.exp (S N) ≤ Real.exp C2 * Real.log N := by
  have h := S_le N hN
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  calc Real.exp (S N) ≤ Real.exp (Real.log (Real.log N) + C2) := Real.exp_le_exp.mpr (by unfold C2; linarith)
    _ = Real.exp C2 * Real.log N := by rw [Real.exp_add, Real.exp_log hlog]; ring

/-- **Chernoff, upper direction.** For `z ≥ 1` and `2 ≤ t ≤ N`:
`Σ_{s ≤ N} z^{ω_t(s)}/s ≤ e^{C₂ + 2} e^{(z-1) C₂} · log N · (log t)^{z-1}`. -/
theorem chernoff_ge_one (N t : ℕ) (ht : 2 ≤ t) (htN : t ≤ N) {z : ℝ} (hz : 1 ≤ z) :
    ∑ s ∈ Icc 1 N, z ^ omegaLE t s / s ≤
      Real.exp (C2 + 2) * Real.exp ((z - 1) * C2) * Real.log N * Real.log t ^ (z - 1) := by
  have hN : 2 ≤ N := ht.trans htN
  have h := chernoff_core N t (by linarith : (0 : ℝ) ≤ z)
  rw [filter_primesLE htN] at h
  have hSt := S_le t ht
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  refine h.trans ?_
  have h1 : Real.exp (S N + 2) ≤ Real.exp 2 * (Real.exp C2 * Real.log N) := by
    rw [Real.exp_add, mul_comm]; exact mul_le_mul_of_nonneg_left (exp_S_le N hN) (Real.exp_pos _).le
  have h2 : Real.exp ((z - 1) * S t) ≤ Real.exp ((z - 1) * C2) * Real.log t ^ (z - 1) := by
    rw [Real.rpow_def_of_pos hlogt, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (z - 1) * S t ≤ (z - 1) * (Real.log (Real.log t) + C2) :=
      mul_le_mul_of_nonneg_left (by unfold C2; linarith) (by linarith)
    linarith
  calc Real.exp (S N + 2) * Real.exp ((z - 1) * S t)
      ≤ (Real.exp 2 * (Real.exp C2 * Real.log N)) * (Real.exp ((z - 1) * C2) * Real.log t ^ (z - 1)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = Real.exp (C2 + 2) * Real.exp ((z - 1) * C2) * Real.log N * Real.log t ^ (z - 1) := by
        rw [Real.exp_add]; ring

/-- **Chernoff, penalty direction.** For `0 ≤ z ≤ 1` and `1 ≤ t ≤ N`, `2 ≤ N`:
`Σ_{s ≤ N} z^{ω_t(s)}/s ≤ e^{C₂ + 2} e^{2(1-z)} · log N · (log (t+1))^{z-1}`. -/
theorem chernoff_le_one (N t : ℕ) (ht : 1 ≤ t) (htN : t ≤ N) (hN : 2 ≤ N) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z ≤ 1) :
    ∑ s ∈ Icc 1 N, z ^ omegaLE t s / s ≤
      Real.exp (C2 + 2) * Real.exp (2 * (1 - z)) * Real.log N * Real.log (t + 1 : ℕ) ^ (z - 1) := by
  have h := chernoff_core N t hz0
  rw [filter_primesLE htN] at h
  have hSt := S_ge t ht
  have hlogt : 0 < Real.log (t + 1 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t + 1))
  refine h.trans ?_
  have h1 : Real.exp (S N + 2) ≤ Real.exp 2 * (Real.exp C2 * Real.log N) := by
    rw [Real.exp_add, mul_comm]; exact mul_le_mul_of_nonneg_left (exp_S_le N hN) (Real.exp_pos _).le
  have h2 : Real.exp ((z - 1) * S t) ≤ Real.exp (2 * (1 - z)) * Real.log (t + 1 : ℕ) ^ (z - 1) := by
    rw [Real.rpow_def_of_pos hlogt, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (z - 1) * S t ≤ (z - 1) * (Real.log (Real.log (t + 1 : ℕ)) - 2) :=
      mul_le_mul_of_nonpos_left hSt (by linarith)
    linarith
  calc Real.exp (S N + 2) * Real.exp ((z - 1) * S t)
      ≤ (Real.exp 2 * (Real.exp C2 * Real.log N)) *
          (Real.exp (2 * (1 - z)) * Real.log (t + 1 : ℕ) ^ (z - 1)) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = Real.exp (C2 + 2) * Real.exp (2 * (1 - z)) * Real.log N * Real.log (t + 1 : ℕ) ^ (z - 1) := by
        rw [Real.exp_add]; ring

end Erdos456Mertens


namespace Erdos456Mertens

open Finset Real Nat

/-- Scales `t_j = 2^(2^j)`. -/
def tj (j : ℕ) : ℕ := 2 ^ (2 ^ j)

lemma tj_mono {i j : ℕ} (h : i ≤ j) : tj i ≤ tj j :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

lemma two_le_tj (j : ℕ) : 2 ≤ tj j := by
  unfold tj
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

lemma log_tj (j : ℕ) : Real.log (tj j) = 2 ^ j * Real.log 2 := by
  unfold tj; push_cast; rw [Real.log_pow]; push_cast; ring

/-- `s` is irregular: at some scale `t_j`, `j ≤ J`, it has more than `C j log 2 + K` prime factors. -/
def Irregular (C K : ℝ) (J s : ℕ) : Prop :=
  ∃ j ∈ Icc 1 J, C * j * Real.log 2 + K < (omegaLE (tj j) s : ℝ)

open scoped Classical in
/-- **R3.** The `1/s`-mass of irregular `s ≤ N` is at most `z^{-K}` times a constant times `log N`,
for any `z > 1` with `z - 1 < C log z` (possible exactly when `C > 1`). -/
theorem irregular_mass (N J : ℕ) (hJ : tj J ≤ N) (C K z : ℝ) (hz : 1 < z)
    (hzC : z - 1 < C * Real.log z) :
    ∑ s ∈ (Icc 1 N).filter (Irregular C K J), (1 : ℝ) / s ≤
      Real.exp (C2 + 2) * Real.exp ((z - 1) * C2) * Real.log 2 ^ (z - 1) *
        ((2 : ℝ) ^ (z - 1) / z ^ (C * Real.log 2) / (1 - (2 : ℝ) ^ (z - 1) / z ^ (C * Real.log 2))) *
        z ^ (-K) * Real.log N := by
  classical
  set r : ℝ := (2 : ℝ) ^ (z - 1) / z ^ (C * Real.log 2) with hr
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.rpow_def_of_pos hz0]
    apply Real.exp_lt_exp.mpr
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  set K0 : ℝ := Real.exp (C2 + 2) * Real.exp ((z - 1) * C2) with hK0
  -- Pointwise: irregular `s` has `1 ≤ Σ_j z^{ω_j(s)} z^{-(C j log 2 + K)}`.
  have hpt : ∀ s ∈ (Icc 1 N).filter (Irregular C K J), (1 : ℝ) / s ≤
      ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) * (z ^ omegaLE (tj j) s / s) := by
    intro s hs
    obtain ⟨hsN, j, hj, hjgt⟩ := mem_filter.mp hs
    have hsR : (0 : ℝ) < s := by simp only [mem_Icc] at hsN; exact_mod_cast (by omega : 0 < s)
    have hterm : (1 : ℝ) / s ≤ z ^ (-(C * j * Real.log 2 + K)) * (z ^ omegaLE (tj j) s / s) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hsR, ← Real.rpow_natCast,
        ← Real.rpow_add hz0]
      apply Real.one_le_rpow hz.le
      linarith
    calc (1 : ℝ) / s ≤ z ^ (-(C * j * Real.log 2 + K)) * (z ^ omegaLE (tj j) s / s) := hterm
      _ ≤ _ := single_le_sum (f := fun j : ℕ ↦ z ^ (-(C * j * Real.log 2 + K)) *
            (z ^ omegaLE (tj j) s / s)) (fun _ _ ↦ by positivity) hj
  calc ∑ s ∈ (Icc 1 N).filter (Irregular C K J), (1 : ℝ) / s
      ≤ ∑ s ∈ (Icc 1 N).filter (Irregular C K J),
          ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) * (z ^ omegaLE (tj j) s / s) := sum_le_sum hpt
    _ ≤ ∑ s ∈ Icc 1 N,
          ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) * (z ^ omegaLE (tj j) s / s) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sum_nonneg (fun _ _ ↦ by positivity))
    _ = ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) * ∑ s ∈ Icc 1 N, z ^ omegaLE (tj j) s / s := by
        rw [sum_comm]; apply sum_congr rfl; intro j _; rw [mul_sum]
    _ ≤ ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) *
          (K0 * Real.log N * Real.log (tj j) ^ (z - 1)) := by
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := chernoff_ge_one N (tj j) (two_le_tj j) ((tj_mono (mem_Icc.mp hj).2).trans hJ) hz.le
        rw [hK0]; exact this
    _ = ∑ j ∈ Icc 1 J, (K0 * Real.log 2 ^ (z - 1) * z ^ (-K) * Real.log N) * r ^ j := by
        apply sum_congr rfl
        intro j _
        rw [log_tj, Real.mul_rpow (by positivity) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le, hr,
          div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (z - 1)), ← Real.rpow_natCast (z ^ (C * Real.log 2)),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hz0.le, ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul (by norm_num), neg_add, Real.rpow_add hz0, Real.rpow_neg hz0.le,
          Real.rpow_neg hz0.le]
        field_simp
    _ ≤ (K0 * Real.log 2 ^ (z - 1) * z ^ (-K) * Real.log N) * (r / (1 - r)) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by
          have : 0 ≤ Real.log N := Real.log_nonneg (by
            have := (two_le_tj J).trans hJ; exact_mod_cast (by omega : 1 ≤ N))
          positivity)
        -- `Σ_{1 ≤ j ≤ J} r^j ≤ r/(1-r)`
        have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := J + 1) hr0.le hr1
        have : Icc 1 J = Ico 1 (J + 1) := rfl
        rw [this]
        simpa using hg
    _ = _ := by ring

end Erdos456Mertens


namespace Erdos456Mertens

open Finset Real Nat

/-- For `d ≤ N` whose prime factors lie in a set `S` of primes `≤ N`, `∏_{p ∈ S} p^{v_p(d)} = d`. -/
lemma prod_S_pow_padicValNat {N d : ℕ} (S : Finset ℕ) (hS : S ⊆ primesLE N) (hd : d ∈ Icc 1 N)
    (hdS : d.primeFactors ⊆ S) : ∏ p ∈ S, p ^ padicValNat p d = d := by
  classical
  simp only [mem_Icc] at hd
  have hfull := Nat.prod_pow_prime_padicValNat d (by omega) (N + 1) (by omega)
  have hsub : S ⊆ (range (N + 1)).filter Nat.Prime := hS
  calc ∏ p ∈ S, p ^ padicValNat p d = ∏ p ∈ (range (N + 1)).filter Nat.Prime, p ^ padicValNat p d := by
        apply prod_subset hsub
        intro p hp hpS
        have hpp : p.Prime := (mem_filter.mp hp).2
        have : Fact p.Prime := ⟨hpp⟩
        have hnd : ¬ p ∣ d := fun hpd ↦ hpS (hdS (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩))
        rw [padicValNat.eq_zero_of_not_dvd hnd, pow_zero]
    _ = d := hfull

/-- **Generalized Euler product.** For a set `S` of primes `≤ N`, weights `c_p ≥ 0` and ratios
`0 ≤ r_p < 1`: `Σ_{d ≤ N, pf(d) ⊆ S} (∏_{p ∣ d} c_p) ∏_p r_p^{v_p(d)} ≤ ∏_{p ∈ S} (1 + c_p r_p/(1 - r_p))`. -/
theorem weighted_euler_le (N : ℕ) (S : Finset ℕ) (hS : S ⊆ primesLE N) (c r : ℕ → ℝ)
    (hc : ∀ p, 0 ≤ c p) (hr0 : ∀ p, 0 ≤ r p) (hr1 : ∀ p ∈ S, r p < 1) :
    ∑ d ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ S),
        (∏ p ∈ d.primeFactors, c p) * ∏ p ∈ S, r p ^ padicValNat p d ≤
      ∏ p ∈ S, (1 + c p * r p / (1 - r p)) := by
  classical
  let g : ℕ → ℕ → ℝ := fun p k ↦ (if k = 0 then 1 else c p) * r p ^ k
  let fac : ℕ → ((p : ℕ) → p ∈ S → ℕ) := fun n p _ ↦ padicValNat p n
  have hSp : ∀ p ∈ S, p.Prime := fun p hp ↦ (mem_primesLE.mp (hS hp)).2
  have hval : ∀ n ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ S),
      (∏ p ∈ n.primeFactors, c p) * ∏ p ∈ S, r p ^ padicValNat p n =
        ∏ x ∈ S.attach, g x.1 (fac n x.1 x.2) := by
    intro n hn
    obtain ⟨hnI, hnS⟩ := mem_filter.mp hn
    simp only [mem_Icc] at hnI
    rw [prod_attach (s := S) (f := fun p ↦ g p (padicValNat p n))]
    simp only [g]
    rw [prod_mul_distrib]
    congr 1
    have hpf : n.primeFactors = S.filter (fun p ↦ padicValNat p n ≠ 0) := by
      ext p
      simp only [mem_filter]
      constructor
      · intro hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have : Fact p.Prime := ⟨hpp⟩
        exact ⟨hnS hp, (dvd_iff_padicValNat_ne_zero (by omega)).mp (Nat.dvd_of_mem_primeFactors hp)⟩
      · rintro ⟨hpS, hv⟩
        have : Fact p.Prime := ⟨hSp p hpS⟩
        exact Nat.mem_primeFactors.mpr ⟨hSp p hpS, (dvd_iff_padicValNat_ne_zero (by omega)).mpr hv, by omega⟩
    rw [hpf, prod_filter]
    apply prod_congr rfl
    intro p _
    split_ifs <;> simp_all
  have hinj : Set.InjOn fac ↑((Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ S)) := by
    intro m hm n hn h
    simp only [coe_filter, Set.mem_setOf_eq] at hm hn
    rw [← prod_S_pow_padicValNat S hS hm.1 hm.2, ← prod_S_pow_padicValNat S hS hn.1 hn.2]
    apply prod_congr rfl
    intro p hp
    have := congrFun (congrFun h p) hp
    simp only [fac] at this
    rw [this]
  have hmaps : ∀ n ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ S),
      fac n ∈ S.pi (fun _ ↦ range (N + 1)) := by
    intro n hn
    obtain ⟨hnI, _⟩ := mem_filter.mp hn
    simp only [mem_Icc] at hnI
    rw [mem_pi]
    intro p hp
    simp only [fac, mem_range]
    have hpp := hSp p hp
    have : Fact p.Prime := ⟨hpp⟩
    have h1 : p ^ padicValNat p n ≤ n := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : padicValNat p n < p ^ padicValNat p n := Nat.lt_pow_self hpp.one_lt
    omega
  have hg0 : ∀ p k, 0 ≤ g p k := fun p k ↦ by
    simp only [g]; split_ifs
    · exact mul_nonneg zero_le_one (pow_nonneg (hr0 p) _)
    · exact mul_nonneg (hc p) (pow_nonneg (hr0 p) _)
  calc _ = ∑ q ∈ ((Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ S)).image fac,
          ∏ x ∈ S.attach, g x.1 (q x.1 x.2) := by
        rw [sum_image hinj]
        exact sum_congr rfl hval
    _ ≤ ∑ q ∈ S.pi (fun _ ↦ range (N + 1)), ∏ x ∈ S.attach, g x.1 (q x.1 x.2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
          exact hmaps n hn
        · intro q _ _
          exact prod_nonneg (fun x _ ↦ hg0 _ _)
    _ = ∏ p ∈ S, ∑ k ∈ range (N + 1), g p k := (prod_sum S (fun _ ↦ range (N + 1)) g).symm
    _ ≤ ∏ p ∈ S, (1 + c p * r p / (1 - r p)) := by
        apply prod_le_prod₀ (fun p _ ↦ sum_nonneg (fun k _ ↦ hg0 p k))
        intro p hp
        rw [sum_range_succ']
        have hg0' : g p 0 = 1 := by simp [g]
        have hgk : ∀ k, g p (k + 1) = c p * r p ^ (k + 1) := by intro k; simp [g]
        rw [hg0', sum_congr rfl (fun k _ ↦ hgk k), ← mul_sum, add_comm]
        have hr1p := hr1 p hp
        have hgeom := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (hr0 p) hr1p
        simp only [Nat.Ico_zero_eq_range] at hgeom
        have hs : ∑ k ∈ range N, r p ^ (k + 1) = r p * ∑ k ∈ range N, r p ^ k := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; ring
        rw [hs]
        have : c p * (r p * ∑ k ∈ range N, r p ^ k) ≤ c p * (r p * (1 / (1 - r p))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (hr0 p)) (hc p)
        have e : c p * (r p * (1 / (1 - r p))) = c p * r p / (1 - r p) := by ring
        linarith

end Erdos456Mertens


namespace Erdos456Mertens

open Finset Real Nat ArithmeticFunction

lemma primeFactors_sub_primesLE {N d : ℕ} (hd : d ∈ Icc 1 N) : d.primeFactors ⊆ primesLE N := by
  intro p hp
  simp only [mem_Icc] at hd
  exact mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hd.2, Nat.prime_of_mem_primeFactors hp⟩

lemma sum_padicValNat_eq_cardFactors {N d : ℕ} (hd : d ∈ Icc 1 N) :
    ∑ p ∈ primesLE N, padicValNat p d = cardFactors d := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  calc ∑ p ∈ d.primeFactors, d.factorization p = ∑ p ∈ d.primeFactors, padicValNat p d :=
        sum_congr rfl (fun p hp ↦ Nat.factorization_def d (Nat.prime_of_mem_primeFactors hp))
    _ = ∑ p ∈ primesLE N, padicValNat p d := by
        apply sum_subset (primeFactors_sub_primesLE hd)
        intro p hp hpd
        have hpp := (mem_primesLE.mp hp).2
        have : Fact p.Prime := ⟨hpp⟩
        simp only [mem_Icc] at hd
        apply padicValNat.eq_zero_of_not_dvd
        intro h
        exact hpd (Nat.mem_primeFactors.mpr ⟨hpp, h, by omega⟩)

lemma prod_weight_eq (w : ℝ) {N d : ℕ} (hd : d ∈ Icc 1 N) :
    ∏ p ∈ primesLE N, (w / p) ^ padicValNat p d = w ^ cardFactors d / d := by
  simp_rw [div_pow]
  rw [prod_div_distrib, prod_pow_eq_pow_sum, sum_padicValNat_eq_cardFactors hd]
  congr 1
  have h := prod_S_pow_padicValNat (primesLE N) subset_rfl hd (primeFactors_sub_primesLE hd)
  exact_mod_cast h

lemma sum_inv_sq_le (N : ℕ) (hN : 1 ≤ N) : ∑ n ∈ Icc 2 N, (1 : ℝ) / n ^ 2 ≤ 1 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    push_cast
    have key : (1 : ℝ) / (N + 1) ^ 2 ≤ 1 / N - 1 / (N + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_primes_inv_sq_le (N : ℕ) : ∑ p ∈ primesLE N, (1 : ℝ) / p ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [primesLE]
  calc ∑ p ∈ primesLE N, (1 : ℝ) / p ^ 2 ≤ ∑ n ∈ Icc 2 N, (1 : ℝ) / n ^ 2 := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
          exact mem_Icc.mpr ⟨hpp.two_le, hpN⟩
        · intro _ _ _; positivity
    _ ≤ 1 - 1 / N := sum_inv_sq_le N h
    _ ≤ 1 := by have : (0 : ℝ) ≤ 1 / N := by positivity
                linarith

lemma local_factor_le {x w c : ℝ} (hx : 2 ≤ x) (hw0 : 0 < w) (hw1 : w ≤ 1) (hc0 : 0 ≤ c)
    (hc : c ≤ 1 + 16 / x) : c * (w / x) / (1 - w / x) ≤ w / x + 34 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hxw : 0 < x - w := by linarith
  have e1 : c * (w / x) / (1 - w / x) = c * (w / (x - w)) := by
    field_simp
  rw [e1]
  have h1 : c * (w / (x - w)) ≤ (1 + 16 / x) * (w / (x - w)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have e2 : (1 + 16 / x) * (w / (x - w)) = (x + 16) * w / (x * (x - w)) := by
    field_simp
  have e3 : w / x + 34 / x ^ 2 = (w * x + 34) / x ^ 2 := by
    field_simp
  have key : (x + 16) * w / (x * (x - w)) ≤ (w * x + 34) / x ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw1) hx0.le, mul_nonneg hw0.le hx0.le,
      mul_nonneg (mul_nonneg hw0.le hx0.le) hx0.le, mul_nonneg (sub_nonneg.mpr hw1) (mul_nonneg hx0.le hx0.le),
      mul_nonneg (sub_nonneg.mpr hx) hx0.le, mul_nonneg (mul_nonneg (sub_nonneg.mpr hw1) hw0.le) hx0.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hw1) hx0.le) hx0.le]
  linarith [h1, e2 ▸ key, e3]

/-- **L1.** For `0 < w ≤ 1` and weights `0 ≤ c_p ≤ 1 + 16/p`:
`Σ_{d ≤ N} (∏_{p ∣ d} c_p) w^Ω(d)/d ≤ exp(34 + w Σ_{p ≤ N} 1/p)`. -/
theorem weighted_sum_le (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (N : ℕ) (c : ℕ → ℝ)
    (hc0 : ∀ p, 0 ≤ c p) (hc : ∀ p, p.Prime → c p ≤ 1 + 16 / p) :
    ∑ d ∈ Icc 1 N, (∏ p ∈ d.primeFactors, c p) * (w ^ cardFactors d / d) ≤ Real.exp (34 + w * S N) := by
  classical
  have hr1 : ∀ p ∈ primesLE N, w / (p : ℝ) < 1 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    rw [div_lt_one (by linarith)]; linarith
  have hE := weighted_euler_le N (primesLE N) subset_rfl c (fun p ↦ w / p) hc0
    (fun p ↦ by positivity) hr1
  have hfilt : (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ primesLE N) = Icc 1 N :=
    filter_true_of_mem (fun d hd ↦ primeFactors_sub_primesLE hd)
  rw [hfilt] at hE
  have hrw : ∑ d ∈ Icc 1 N, (∏ p ∈ d.primeFactors, c p) * (w ^ cardFactors d / d) =
      ∑ d ∈ Icc 1 N, (∏ p ∈ d.primeFactors, c p) * ∏ p ∈ primesLE N, (w / p) ^ padicValNat p d :=
    sum_congr rfl (fun d hd ↦ by rw [prod_weight_eq w hd])
  rw [hrw]
  refine hE.trans ?_
  calc ∏ p ∈ primesLE N, (1 + c p * (w / p) / (1 - w / p))
      ≤ ∏ p ∈ primesLE N, Real.exp (w * (1 / p) + 34 * (1 / p ^ 2)) := by
        apply prod_le_prod₀
        · intro p hp
          have := hr1 p hp
          have : 0 ≤ c p * (w / p) / (1 - w / p) := by
            apply div_nonneg (mul_nonneg (hc0 p) (by positivity)); linarith
          linarith
        · intro p hp
          have hpp := (mem_primesLE.mp hp).2
          have hx : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have := local_factor_le hx hw0 hw1 (hc0 p) (hc p hpp)
          calc 1 + c p * (w / p) / (1 - w / p) ≤ (w * (1 / p) + 34 * (1 / p ^ 2)) + 1 := by
                have e : w * (1 / (p : ℝ)) + 34 * (1 / p ^ 2) = w / p + 34 / p ^ 2 := by ring
                linarith
            _ ≤ _ := Real.add_one_le_exp _
    _ = Real.exp (w * S N + 34 * ∑ p ∈ primesLE N, (1 : ℝ) / p ^ 2) := by
        rw [← Real.exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum, S]
    _ ≤ Real.exp (34 + w * S N) := by
        apply Real.exp_le_exp.mpr
        have := sum_primes_inv_sq_le N
        linarith

end Erdos456Mertens


namespace Erdos456Mertens

open Finset Real Nat ArithmeticFunction

lemma sum_padicValNat_eq_cardFactors' {N d : ℕ} (S : Finset ℕ) (hS : S ⊆ primesLE N)
    (hd : d ∈ Icc 1 N) (hdS : d.primeFactors ⊆ S) :
    ∑ p ∈ S, padicValNat p d = cardFactors d := by
  rw [← sum_padicValNat_eq_cardFactors hd]
  apply sum_subset hS
  intro p hp hpS
  have hpp := (mem_primesLE.mp hp).2
  have : Fact p.Prime := ⟨hpp⟩
  simp only [mem_Icc] at hd
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  exact hpS (hdS (Nat.mem_primeFactors.mpr ⟨hpp, h, by omega⟩))

lemma smooth_term_eq (w σ : ℝ) {N d : ℕ} (S : Finset ℕ) (hS : S ⊆ primesLE N) (hd : d ∈ Icc 1 N)
    (hdS : d.primeFactors ⊆ S) :
    ∏ p ∈ S, (w * (p : ℝ) ^ (σ - 1)) ^ padicValNat p d = w ^ cardFactors d * (d : ℝ) ^ (σ - 1) := by
  simp_rw [mul_pow]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, sum_padicValNat_eq_cardFactors' S hS hd hdS]
  congr 1
  have h1 : ∀ p ∈ S, ((p : ℝ) ^ (σ - 1)) ^ padicValNat p d = ((p : ℝ) ^ padicValNat p d) ^ (σ - 1) := by
    intro p _
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), mul_comm]
  rw [prod_congr rfl h1, Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
  congr 1
  have h := prod_S_pow_padicValNat S hS hd hdS
  exact_mod_cast h

/-- **L3 (Rankin).** For `σ ≥ 0`, `T ≥ 1`, `y ≤ N` and `w p^(σ-1) < 1` on primes `p ≤ y`:
`Σ_{T < d ≤ N, d y-smooth} w^Ω(d)/d ≤ T^(-σ) ∏_{p ≤ y} (1 + r_p/(1 - r_p))`, `r_p = w p^(σ-1)`. -/
theorem rankin (w σ : ℝ) (hw : 0 ≤ w) (hσ : 0 ≤ σ) (T N y : ℕ) (hT : 1 ≤ T) (hyN : y ≤ N)
    (hr1 : ∀ p ∈ primesLE y, w * (p : ℝ) ^ (σ - 1) < 1) :
    ∑ d ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ primesLE y ∧ T < d),
        w ^ cardFactors d / (d : ℝ) ≤
      (T : ℝ) ^ (-σ) * ∏ p ∈ primesLE y,
        (1 + w * (p : ℝ) ^ (σ - 1) / (1 - w * (p : ℝ) ^ (σ - 1))) := by
  classical
  have hS : primesLE y ⊆ primesLE N := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_primesLE.mp hp
    exact mem_primesLE.mpr ⟨h1.trans hyN, h2⟩
  have hE := weighted_euler_le N (primesLE y) hS (fun _ ↦ 1) (fun p ↦ w * (p : ℝ) ^ (σ - 1))
    (fun _ ↦ zero_le_one) (fun p ↦ by positivity) hr1
  simp only [prod_const_one, one_mul] at hE
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  calc ∑ d ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ primesLE y ∧ T < d),
        w ^ cardFactors d / (d : ℝ)
      ≤ ∑ d ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ primesLE y ∧ T < d),
          (T : ℝ) ^ (-σ) * (w ^ cardFactors d * (d : ℝ) ^ (σ - 1)) := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hdI, _, hTd⟩ := mem_filter.mp hd
        have hd0 : (0 : ℝ) < d := by simp only [mem_Icc] at hdI; exact_mod_cast hdI.1
        have hTd' : (T : ℝ) ≤ d := by exact_mod_cast hTd.le
        have hdec : (d : ℝ) ^ (-σ) ≤ (T : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hT0 hTd' (by linarith)
        have e : w ^ cardFactors d / (d : ℝ) = (d : ℝ) ^ (-σ) * (w ^ cardFactors d * (d : ℝ) ^ (σ - 1)) := by
          rw [mul_left_comm, ← Real.rpow_add hd0]
          simp only [neg_add_cancel_comm, add_sub_cancel, show -σ + (σ - 1) = -1 by ring,
            Real.rpow_neg_one]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right hdec (by positivity)
    _ = (T : ℝ) ^ (-σ) * ∑ d ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ primesLE y ∧ T < d),
          ∏ p ∈ primesLE y, (w * (p : ℝ) ^ (σ - 1)) ^ padicValNat p d := by
        rw [mul_sum]
        apply sum_congr rfl
        intro d hd
        obtain ⟨hdI, hdS, _⟩ := mem_filter.mp hd
        rw [smooth_term_eq w σ (primesLE y) hS hdI hdS]
    _ ≤ (T : ℝ) ^ (-σ) * ∑ d ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ primesLE y),
          ∏ p ∈ primesLE y, (w * (p : ℝ) ^ (σ - 1)) ^ padicValNat p d := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          simp only [mem_filter] at hd ⊢
          exact ⟨hd.1, hd.2.1⟩
        · intro d _ _
          exact prod_nonneg (fun p _ ↦ by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)

end Erdos456Mertens



namespace Erdos456D

open Finset

/-- `τ(n) ≤ 2 √n`: divisors above `√n` pair with divisors below it. -/
theorem card_divisors_le_two_sqrt (n : ℕ) : (n.divisors.card : ℝ) ≤ 2 * Real.sqrt n := by
  classical
  set r := Nat.sqrt n with hr
  have hsplit : n.divisors = n.divisors.filter (· ≤ r) ∪ n.divisors.filter (fun d ↦ ¬ d ≤ r) :=
    (filter_union_filter_not_eq (p := (· ≤ r)) n.divisors).symm
  have hlow : (n.divisors.filter (· ≤ r)).card ≤ r := by
    calc (n.divisors.filter (· ≤ r)).card ≤ (Icc 1 r).card := by
          apply card_le_card
          intro d hd
          simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
          exact ⟨Nat.pos_of_dvd_of_pos hd.1.1 (Nat.pos_of_ne_zero hd.1.2), hd.2⟩
      _ = r := by simp
  have hhigh : (n.divisors.filter (fun d ↦ ¬ d ≤ r)).card ≤ r := by
    calc (n.divisors.filter (fun d ↦ ¬ d ≤ r)).card
        ≤ (n.divisors.filter (· ≤ r)).card := by
          apply card_le_card_of_injOn (fun d ↦ n / d)
          · intro d hd
            simp only [coe_filter, Nat.mem_divisors, not_le, Set.mem_setOf_eq] at hd ⊢
            obtain ⟨⟨hdn, hn0⟩, hrd⟩ := hd
            refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn0⟩, ?_⟩
            -- `d > √n` forces `n / d ≤ √n`
            by_contra h
            push_neg at h
            have h1 : r + 1 ≤ d := hrd
            have h2 : r + 1 ≤ n / d := h
            have h3 : (r + 1) * (r + 1) ≤ d * (n / d) := Nat.mul_le_mul h1 h2
            rw [Nat.mul_div_cancel' hdn] at h3
            exact absurd h3 (not_le.mpr (Nat.lt_succ_sqrt n))
          · intro a ha b hb hab
            simp only [coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at ha hb
            simp only at hab
            have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (Nat.pos_of_ne_zero ha.1.2)
            have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb.1.1 (Nat.pos_of_ne_zero hb.1.2)
            have e1 := Nat.div_mul_cancel ha.1.1
            have e2 := Nat.div_mul_cancel hb.1.1
            rw [hab] at e1
            have : n / b * a = n / b * b := by rw [e1, e2]
            have hnb : 0 < n / b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hb.1.2) hb.1.1) hb0
            exact Nat.eq_of_mul_eq_mul_left hnb this
      _ ≤ r := hlow
  have hcard : n.divisors.card ≤ 2 * r := by
    calc n.divisors.card ≤ (n.divisors.filter (· ≤ r)).card +
          (n.divisors.filter (fun d ↦ ¬ d ≤ r)).card := by
          conv_lhs => rw [hsplit]
          exact card_union_le _ _
      _ ≤ 2 * r := by omega
  have hrs : (r : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' n
  calc (n.divisors.card : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = 2 * r := by push_cast; ring
    _ ≤ 2 * Real.sqrt n := by linarith

end Erdos456D



/-! Step C, part 1: the exact witness structure for Erdős 456 (i).

For `n = P s` with `P` prime and `P > b s`, where `p n = b n + 1`: if `m n < p n`, then there is
`t ≥ 1` with `t P + 1` prime and `(t P + 1) · m(s / gcd(s, t)) ≤ b n`. -/

namespace Erdos456StepC

open Erdos456

/-- A prime dividing `φ(k)` either has its square dividing `k`, or divides `r - 1` for a prime `r ∣ k`. -/
lemma prime_dvd_totient {P k : ℕ} (hP : P.Prime) (hk : k ≠ 0) (h : P ∣ k.totient) :
    P ^ 2 ∣ k ∨ ∃ r, r.Prime ∧ r ∣ k ∧ P ∣ r - 1 := by
  rw [Nat.totient_eq_prod_factorization hk] at h
  obtain ⟨q, hq, hdvd⟩ := (Prime.dvd_finsuppProd_iff hP.prime).mp h
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (by rwa [Nat.support_factorization] at hq)
  have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors (by rwa [Nat.support_factorization] at hq)
  rcases (Nat.Prime.dvd_mul hP).mp hdvd with h1 | h1
  · -- `P ∣ q ^ (v - 1)`, so `P = q` and `v ≥ 2`.
    left
    have hv : 1 ≤ k.factorization q - 1 := by
      by_contra hv
      push_neg at hv
      have : k.factorization q - 1 = 0 := by omega
      rw [this, pow_zero] at h1
      exact hP.one_lt.ne' (Nat.dvd_one.mp h1)
    have hPq : P = q := (Nat.prime_dvd_prime_iff_eq hP hqprime).mp (hP.dvd_of_dvd_pow h1)
    subst hPq
    calc P ^ 2 ∣ P ^ k.factorization P := pow_dvd_pow P (by omega)
      _ ∣ k := Nat.ordProj_dvd k P
  · right
    exact ⟨q, hqprime, hqk, h1⟩

lemma m_le_of_mem {v k : ℕ} (hk : 0 < k) (h : v ∣ k.totient) : m v ≤ k :=
  Nat.sInf_le ⟨hk, h⟩

/-- **C1: witness structure.** -/
theorem witness_structure {n P s b : ℕ} (hn : n = P * s) (hP : P.Prime) (hs : 0 < s)
    (hPbs : b * s < P) (hpn : p n = b * n + 1) (hm : m n < p n) :
    ∃ t : ℕ, 1 ≤ t ∧ (t * P + 1).Prime ∧ (t * P + 1) * m (s / Nat.gcd s t) ≤ b * n := by
  have hP1 : 1 < P := hP.one_lt
  have hn0 : 0 < n := by rw [hn]; positivity
  -- `k = m n` lies in the defining set: it is nonempty since `p n` belongs to it.
  have hne : {k : ℕ | 0 < k ∧ n ∣ Nat.totient k}.Nonempty := by
    refine ⟨b * n + 1, by omega, ?_⟩
    have hprime : (b * n + 1).Prime := by
      have := Nat.sInf_mem (s := {k : ℕ | k.Prime ∧ k ≡ 1 [MOD n]}) (by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have : p n = 0 := by unfold p; rw [hemp, Nat.sInf_empty]
        omega)
      rw [← hpn]; exact this.1
    rw [Nat.totient_prime hprime, Nat.add_sub_cancel]
    exact dvd_mul_left n b
  have hmem := Nat.sInf_mem hne
  set k := m n with hk
  have hkmem : 0 < k ∧ n ∣ k.totient := hmem
  have hkle : k ≤ b * n := by omega
  have hPn : P ∣ n := by rw [hn]; exact dvd_mul_right P s
  have hPphi : P ∣ k.totient := hPn.trans hkmem.2
  -- `P² > b n ≥ k`.
  have hP2 : b * n < P ^ 2 := by
    rw [hn, sq]
    calc b * (P * s) = (b * s) * P := by ring
      _ < P * P := Nat.mul_lt_mul_of_pos_right hPbs (by omega)
  rcases prime_dvd_totient hP hkmem.1.ne' hPphi with h2 | ⟨r, hr, hrk, hPr⟩
  · exfalso
    have := Nat.le_of_dvd hkmem.1 h2
    omega
  · obtain ⟨t, ht⟩ := hPr
    have hr1 : 1 ≤ r := hr.one_lt.le
    have hreq : r = t * P + 1 := by rw [mul_comm]; omega
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, zero_mul, zero_add] at hreq; exact absurd hreq hr.one_lt.ne'
      · exact h0
    obtain ⟨k', hk'⟩ := hrk
    have hk'0 : 0 < k' := by
      rcases Nat.eq_zero_or_pos k' with h0 | h0
      · rw [h0, mul_zero] at hk'; omega
      · exact h0
    -- `r ∤ k'`, since `r² > b n ≥ k`.
    have hrP : P < r := by rw [hreq]; nlinarith
    have hcop : Nat.Coprime r k' := by
      rw [Nat.Prime.coprime_iff_not_dvd hr]
      rintro ⟨j, hj⟩
      have : r * r ∣ k := ⟨j, by rw [hk', hj]; ring⟩
      have hle := Nat.le_of_dvd hkmem.1 this
      nlinarith
    have hphi : k.totient = t * P * k'.totient := by
      rw [hk', Nat.totient_mul hcop, Nat.totient_prime hr, hreq, Nat.add_sub_cancel]
    -- `P s ∣ t P φ(k')`, so `s ∣ t φ(k')`, so `s / gcd(s, t) ∣ φ(k')`.
    have hdiv : s ∣ t * k'.totient := by
      have h1 : P * s ∣ P * (t * k'.totient) := by
        rw [← hn, show P * (t * k'.totient) = t * P * k'.totient by ring, ← hphi]
        exact hkmem.2
      exact Nat.dvd_of_mul_dvd_mul_left hP.pos h1
    have hs' : s / Nat.gcd s t ∣ k'.totient := by
      have hg : 0 < Nat.gcd s t := Nat.gcd_pos_of_pos_left _ hs
      have hcop' : Nat.Coprime (s / Nat.gcd s t) (t / Nat.gcd s t) :=
        Nat.coprime_div_gcd_div_gcd hg
      have h2 : s / Nat.gcd s t ∣ (t / Nat.gcd s t) * k'.totient := by
        have := Nat.div_dvd_div (k := Nat.gcd s t) (Nat.gcd_dvd_left s t) hdiv
        rwa [Nat.mul_div_right_comm (Nat.gcd_dvd_right s t) k'.totient] at this
      exact hcop'.dvd_of_dvd_mul_left h2
    refine ⟨t, ht1, hreq ▸ hr, ?_⟩
    calc (t * P + 1) * m (s / Nat.gcd s t) ≤ (t * P + 1) * k' :=
          Nat.mul_le_mul_left _ (m_le_of_mem hk'0 hs')
      _ = k := by rw [hk', hreq]
      _ ≤ b * n := hkle

lemma dvd_totient_mul_self (v : ℕ) : v ∣ (v * v).totient := by
  rcases Nat.eq_zero_or_pos v with h0 | hv
  · simp [h0]
  have h := Nat.totient_gcd_mul_totient_mul v v
  rw [Nat.gcd_self] at h
  have hφ : 0 < v.totient := Nat.totient_pos.mpr hv
  have : (v * v).totient = v.totient * v := by
    have h' : v.totient * (v * v).totient = v.totient * (v.totient * v) := by rw [h]; ring
    exact Nat.eq_of_mul_eq_mul_left hφ h'
  rw [this]
  exact dvd_mul_left v _

lemma one_le_m {v : ℕ} (hv : 1 ≤ v) : 1 ≤ m v := by
  have hne : {k : ℕ | 0 < k ∧ v ∣ Nat.totient k}.Nonempty :=
    ⟨v * v, by positivity, dvd_totient_mul_self v⟩
  exact (Nat.sInf_mem hne).1

lemma m_one : m 1 = 1 := by
  apply le_antisymm (m_le_of_mem one_pos (one_dvd _)) (one_le_m le_rfl)

/-- **C1′: the counting form.** If additionally `b n + 1` is the *first* prime `≡ 1 (mod n)`, a bad
`n = P s` yields a proper divisor `g` of `s` and `u ≥ 1` with `g u P + 1` prime and
`g u · m(s/g) < b s`. -/
theorem witness_divisor {n P s b : ℕ} (hn : n = P * s) (hP : P.Prime) (hs : 0 < s)
    (hPbs : b * s < P) (hpn : p n = b * n + 1)
    (hfirst : ∀ i, 1 ≤ i → i < b → ¬ (i * n + 1).Prime) (hm : m n < p n) :
    ∃ g u : ℕ, g ∣ s ∧ g < s ∧ 1 ≤ u ∧ (g * u * P + 1).Prime ∧ g * u * m (s / g) < b * s := by
  obtain ⟨t, ht1, htp, hle⟩ := witness_structure hn hP hs hPbs hpn hm
  set g := Nat.gcd s t with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have hgs : g ∣ s := Nat.gcd_dvd_left s t
  have hgt : g ∣ t := Nat.gcd_dvd_right s t
  obtain ⟨u, hu⟩ := hgt
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, mul_zero] at hu; omega
    · exact h0
  have hsg : 1 ≤ s / g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg0
  have hm1 := one_le_m hsg
  -- `t P m(s/g) < (t P + 1) m(s/g) ≤ b n = b P s`, so `t m(s/g) < b s`.
  have hlt : t * m (s / g) < b * s := by
    have h1 : t * P * m (s / g) < (t * P + 1) * m (s / g) := by nlinarith
    have h2 : (t * P + 1) * m (s / g) ≤ b * s * P := by rw [hn] at hle; linarith [hle]
    have h3 : t * m (s / g) * P < b * s * P := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right h3
  refine ⟨g, u, hgs, ?_, hu1, by rw [← hu]; exact htp, by rw [← hu]; exact hlt⟩
  -- `g = s` would make `u n + 1` an earlier prime.
  rcases Nat.lt_or_ge g s with h | h
  · exact h
  · exfalso
    have hgeq : g = s := le_antisymm (Nat.le_of_dvd hs hgs) h
    rw [hgeq, Nat.div_self hs, m_one, mul_one] at hlt
    rw [hgeq] at hu
    have hub : u < b := by
      rw [hu] at hlt
      have : s * u < s * b := by linarith [mul_comm b s]
      exact Nat.lt_of_mul_lt_mul_left this
    apply hfirst u hu1 hub
    rw [hn, show u * (P * s) + 1 = t * P + 1 by rw [hu]; ring]
    exact htp

/-- `m n` belongs to its defining set (the set is nonempty since `n ∣ φ(n²)`). -/
lemma m_mem (n : ℕ) (hn : 0 < n) : 0 < m n ∧ n ∣ (m n).totient := by
  have hne : {k : ℕ | 0 < k ∧ n ∣ Nat.totient k}.Nonempty :=
    ⟨n * n, by positivity, dvd_totient_mul_self n⟩
  exact Nat.sInf_mem hne

/-- If `e ∣ a φ(k)` then `m(e / gcd(e, a)) ≤ k`. -/
lemma m_div_gcd_le {e a k : ℕ} (he : 0 < e) (hk : 0 < k) (h : e ∣ a * k.totient) :
    m (e / Nat.gcd e a) ≤ k := by
  apply m_le_of_mem hk
  have hg : 0 < Nat.gcd e a := Nat.gcd_pos_of_pos_left _ he
  have hcop : Nat.Coprime (e / Nat.gcd e a) (a / Nat.gcd e a) := Nat.coprime_div_gcd_div_gcd hg
  have h2 : e / Nat.gcd e a ∣ (a / Nat.gcd e a) * k.totient := by
    have := Nat.div_dvd_div (k := Nat.gcd e a) (Nat.gcd_dvd_left e a) h
    rwa [Nat.mul_div_right_comm (Nat.gcd_dvd_right e a) k.totient] at this
  exact hcop.dvd_of_dvd_mul_left h2

/-- **D1: the recursion for `m`.** For `d = Q e` with `Q` the largest prime factor and `Q ∥ d`:
either a prime `t Q + 1` gives `(t Q + 1) · m(e / gcd(e, t)) ≤ m(Q e)`, or
`Q² · m(e / gcd(e, Q - 1)) ≤ m(Q e)`. -/
theorem m_recursion {Q e : ℕ} (hQ : Q.Prime) (he : 0 < e) (hQe : ¬ Q ∣ e)
    (hmax : ∀ p, p.Prime → p ∣ e → p ≤ Q) :
    (∃ t, 1 ≤ t ∧ (t * Q + 1).Prime ∧ (t * Q + 1) * m (e / Nat.gcd e t) ≤ m (Q * e)) ∨
      Q ^ 2 * m (e / Nat.gcd e (Q - 1)) ≤ m (Q * e) := by
  obtain ⟨hk0, hkdvd⟩ := m_mem (Q * e) (by have := hQ.pos; positivity)
  set k := m (Q * e) with hk
  have hQphi : Q ∣ k.totient := (dvd_mul_right Q e).trans hkdvd
  have hcopQe : Nat.Coprime Q e := (Nat.Prime.coprime_iff_not_dvd hQ).mpr hQe
  rcases prime_dvd_totient hQ hk0.ne' hQphi with h2 | ⟨r, hr, hrk, hQr⟩
  · -- Case II: `Q² ∣ k`.
    right
    set b := k.factorization Q with hb
    set k'' := k / Q ^ b with hk''
    have hsplit : Q ^ b * k'' = k := Nat.ordProj_mul_ordCompl_eq_self k Q
    have hb2 : 2 ≤ b := by
      rw [hb]; exact (hQ.pow_dvd_iff_le_factorization hk0.ne').mp h2
    have hcop'' : Nat.Coprime Q k'' := Nat.coprime_ordCompl hQ hk0.ne'
    have hk''0 : 0 < k'' := by
      rcases Nat.eq_zero_or_pos k'' with h0 | h0
      · rw [h0, mul_zero] at hsplit; omega
      · exact h0
    have hphi : k.totient = Q ^ (b - 1) * (Q - 1) * k''.totient := by
      rw [← hsplit, Nat.totient_mul (Nat.Coprime.pow_left b hcop''),
        Nat.totient_prime_pow hQ (by omega)]
    -- `Q e ∣ Q^{b-1} (Q-1) φ(k'')`, so `e ∣ (Q - 1) φ(k'')`.
    have he_dvd : e ∣ (Q - 1) * k''.totient := by
      have h1 : Q * e ∣ Q * (Q ^ (b - 2) * ((Q - 1) * k''.totient)) := by
        have : Q * (Q ^ (b - 2) * ((Q - 1) * k''.totient)) = k.totient := by
          rw [hphi, show b - 1 = (b - 2) + 1 by omega, pow_succ]; ring
        rw [this]; exact hkdvd
      have h1' := Nat.dvd_of_mul_dvd_mul_left hQ.pos h1
      exact (Nat.Coprime.pow_right (b - 2) hcopQe.symm).dvd_of_dvd_mul_left h1'
    have hm := m_div_gcd_le he hk''0 he_dvd
    calc Q ^ 2 * m (e / Nat.gcd e (Q - 1)) ≤ Q ^ b * k'' :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hQ.pos hb2) hm
      _ = k := hsplit
  · -- Case I: a prime `r ≡ 1 (mod Q)` divides `k`.
    left
    obtain ⟨t, ht⟩ := hQr
    have hr1 : 1 ≤ r := hr.one_lt.le
    have hreq : r = t * Q + 1 := by rw [mul_comm]; omega
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · rw [h0, zero_mul, zero_add] at hreq; exact absurd hreq hr.one_lt.ne'
      · exact h0
    -- `r > Q`, so `r ∤ e`.
    have hrQ : Q < r := by rw [hreq]; nlinarith [hQ.pos]
    have hre : ¬ r ∣ e := fun hd ↦ absurd (hmax r hr hd) (by omega)
    set c := k.factorization r with hc
    set k' := k / r ^ c with hk'
    have hsplit : r ^ c * k' = k := Nat.ordProj_mul_ordCompl_eq_self k r
    have hc1 : 1 ≤ c := by
      rw [hc]; exact (hr.pow_dvd_iff_le_factorization hk0.ne').mp (by rwa [pow_one])
    have hcop' : Nat.Coprime r k' := Nat.coprime_ordCompl hr hk0.ne'
    have hk'0 : 0 < k' := by
      rcases Nat.eq_zero_or_pos k' with h0 | h0
      · rw [h0, mul_zero] at hsplit; omega
      · exact h0
    have hphi : k.totient = r ^ (c - 1) * (t * Q) * k'.totient := by
      rw [← hsplit, Nat.totient_mul (Nat.Coprime.pow_left c hcop'),
        Nat.totient_prime_pow hr (by omega), hreq, Nat.add_sub_cancel]
    have he_dvd : e ∣ t * k'.totient := by
      have h1 : Q * e ∣ Q * (r ^ (c - 1) * (t * k'.totient)) := by
        have : Q * (r ^ (c - 1) * (t * k'.totient)) = k.totient := by rw [hphi]; ring
        rw [this]; exact hkdvd
      have h1' := Nat.dvd_of_mul_dvd_mul_left hQ.pos h1
      have hcopre : Nat.Coprime e (r ^ (c - 1)) :=
        Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hr).mpr hre).symm
      exact hcopre.dvd_of_dvd_mul_left h1'
    have hm := m_div_gcd_le he hk'0 he_dvd
    refine ⟨t, ht1, hreq ▸ hr, ?_⟩
    calc (t * Q + 1) * m (e / Nat.gcd e t) ≤ r ^ c * k' := by
          rw [← hreq]
          exact Nat.mul_le_mul (by
            calc r = r ^ 1 := (pow_one r).symm
              _ ≤ r ^ c := Nat.pow_le_pow_right hr.pos hc1) hm
      _ = k := hsplit

end Erdos456StepC


-- ===== D5.2a: combinatorial transfer lemmas

namespace Erdos456D

open Finset Erdos456 Erdos456StepC

/-- Transfer a sum along an injection given by existential witnesses with a left inverse `key`. -/
lemma sum_le_of_exists_inj {α : Type*} [DecidableEq α] [Inhabited α] {D : Finset ℕ} {X : Finset α} (f : ℕ → ℝ)
    (H : α → ℝ) (key : α → ℕ) (hH : ∀ x ∈ X, 0 ≤ H x)
    (h : ∀ d ∈ D, ∃ x ∈ X, key x = d ∧ f d ≤ H x) : ∑ d ∈ D, f d ≤ ∑ x ∈ X, H x := by
  classical
  choose! ψ hψX hψk hψf using h
  calc ∑ d ∈ D, f d ≤ ∑ d ∈ D, H (ψ d) := sum_le_sum hψf
    _ = ∑ x ∈ D.image ψ, H x := by
        rw [sum_image]
        intro a ha b hb hab
        rw [← hψk a ha, ← hψk b hb]
        exact congrArg key hab
    _ ≤ ∑ x ∈ X, H x := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
          exact hψX d hd
        · intro x hx _
          exact hH x hx

/-- **The `u`-split.** If every `Q ∈ A` has some `u_Q ≥ 1` with `g u_Q Q + 1` prime, then
`Σ 1/(u_Q Q) ≤ Σ_{v ≤ U} (1/v) Σ_{Q ∈ A, g v Q + 1 prime} 1/Q + (1/U) Σ_{Q ∈ A} 1/Q`. -/
lemma u_split (A : Finset ℕ) (u : ℕ → ℕ) (g U : ℕ) (hU : 1 ≤ U)
    (hu : ∀ Q ∈ A, 1 ≤ u Q ∧ (g * u Q * Q + 1).Prime) :
    ∑ Q ∈ A, (1 : ℝ) / (u Q * Q) ≤
      ∑ v ∈ Icc 1 U, (1 / (v : ℝ)) *
          ∑ Q ∈ A.filter (fun Q ↦ (g * v * Q + 1).Prime), (1 : ℝ) / Q +
        (1 / (U : ℝ)) * ∑ Q ∈ A, (1 : ℝ) / Q := by
  classical
  have hsplit := (sum_filter_add_sum_filter_not A (fun Q ↦ u Q ≤ U)
    (fun Q ↦ (1 : ℝ) / (u Q * Q))).symm
  rw [hsplit]
  have hUpos : (0 : ℝ) < U := by exact_mod_cast hU
  apply _root_.add_le_add
  · calc ∑ Q ∈ A.filter (fun Q ↦ u Q ≤ U), (1 : ℝ) / (u Q * Q)
        ≤ ∑ Q ∈ A, ∑ v ∈ Icc 1 U, (if (g * v * Q + 1).Prime then (1 : ℝ) / (v * Q) else 0) := by
          calc _ ≤ ∑ Q ∈ A.filter (fun Q ↦ u Q ≤ U),
                ∑ v ∈ Icc 1 U, (if (g * v * Q + 1).Prime then (1 : ℝ) / (v * Q) else 0) := by
                apply sum_le_sum
                intro Q hQ
                obtain ⟨hQA, hQU⟩ := mem_filter.mp hQ
                have hmem : u Q ∈ Icc 1 U := mem_Icc.mpr ⟨(hu Q hQA).1, hQU⟩
                have := single_le_sum (f := fun v ↦ if (g * v * Q + 1).Prime then
                    (1 : ℝ) / (v * Q) else 0) (fun v _ ↦ by split_ifs <;> positivity) hmem
                simp only [(hu Q hQA).2, if_true] at this
                exact this
            _ ≤ _ := by
                apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                intro Q _ _
                exact sum_nonneg (fun v _ ↦ by split_ifs <;> positivity)
      _ = ∑ v ∈ Icc 1 U, ∑ Q ∈ A, (if (g * v * Q + 1).Prime then (1 : ℝ) / (v * Q) else 0) :=
          sum_comm
      _ = _ := by
          apply sum_congr rfl
          intro v _
          rw [sum_filter, mul_sum]
          apply sum_congr rfl
          intro Q _
          split_ifs
          · rw [one_div_mul_one_div]
          · simp
  · rw [mul_sum]
    calc ∑ Q ∈ A.filter (fun Q ↦ ¬ u Q ≤ U), (1 : ℝ) / (u Q * Q)
        ≤ ∑ Q ∈ A.filter (fun Q ↦ ¬ u Q ≤ U), 1 / (U : ℝ) * (1 / Q) := by
          apply sum_le_sum
          intro Q hQ
          obtain ⟨_, hQU⟩ := mem_filter.mp hQ
          have hUu : (U : ℝ) ≤ u Q := by exact_mod_cast (not_le.mp hQU).le
          rw [one_div_mul_one_div]
          rcases Nat.eq_zero_or_pos Q with h0 | h0
          · simp [h0]
          · have : (0 : ℝ) < Q := by exact_mod_cast h0
            apply one_div_le_one_div_of_le (by positivity)
            exact mul_le_mul_of_nonneg_right hUu this.le
      _ ≤ ∑ Q ∈ A, 1 / (U : ℝ) * (1 / Q) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro Q _ _
          positivity

/-- `m(d) ≥ d` for `d ≥ 1`. -/
lemma le_m {d : ℕ} (hd : 0 < d) : d ≤ m d := by
  obtain ⟨hm0, hdvd⟩ := m_mem d hd
  exact (Nat.le_of_dvd (Nat.totient_pos.mpr hm0) hdvd).trans (Nat.totient_le _)

/-- Least admissible `u` for the pair `(g, Q)`. -/
noncomputable def umin (g Q : ℕ) : ℕ := sInf {u | 1 ≤ u ∧ (g * u * Q + 1).Prime}

lemma umin_spec {g Q u : ℕ} (hu : 1 ≤ u) (hp : (g * u * Q + 1).Prime) :
    umin g Q ≤ u ∧ 1 ≤ umin g Q ∧ (g * umin g Q * Q + 1).Prime := by
  have hne : ({u | 1 ≤ u ∧ (g * u * Q + 1).Prime} : Set ℕ).Nonempty := ⟨u, hu, hp⟩
  have hmem := Nat.sInf_mem hne
  exact ⟨Nat.sInf_le ⟨hu, hp⟩, hmem.1, hmem.2⟩

open ArithmeticFunction in
/-- **Case I, per term.** In Case I of D1, `d = Q e` transfers to `d' = e/g` with
`w^Ω(d)/m(d) ≤ w · (w^Ω(g)/g) · (w^Ω(d')/m(d')) / (umin(g,Q) Q)`. -/
theorem caseI_term {Q e t : ℕ} (w : ℝ) (hw : 0 ≤ w) (hQ : Q.Prime) (he : 0 < e) (ht : 1 ≤ t)
    (hp : (t * Q + 1).Prime) (hle : (t * Q + 1) * m (e / Nat.gcd e t) ≤ m (Q * e)) :
    ∃ g d', e = g * d' ∧ 1 ≤ g ∧ 1 ≤ d' ∧ 1 ≤ umin g Q ∧ (g * umin g Q * Q + 1).Prime ∧
      w ^ cardFactors (Q * e) / (m (Q * e) : ℝ) ≤
        w * (w ^ cardFactors g / g) * (w ^ cardFactors d' / (m d' : ℝ)) *
          (1 / ((umin g Q : ℝ) * Q)) := by
  set g := Nat.gcd e t with hg
  set d' := e / g with hd'
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ he
  have hge : g ∣ e := Nat.gcd_dvd_left e t
  have hgt : g ∣ t := Nat.gcd_dvd_right e t
  have he' : e = g * d' := (Nat.mul_div_cancel' hge).symm
  have hd'0 : 0 < d' := Nat.div_pos (Nat.le_of_dvd he hge) hg0
  obtain ⟨u, hu⟩ := hgt
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hu; omega
    · exact h
  have hpu : (g * u * Q + 1).Prime := by rw [← hu]; exact hp
  obtain ⟨humin_le, humin1, humin_p⟩ := umin_spec hu1 hpu
  refine ⟨g, d', he', hg0, hd'0, humin1, humin_p, ?_⟩
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ.pos
  have hmd' : (0 : ℝ) < m d' := by exact_mod_cast (m_mem d' hd'0).1
  have hum : (0 : ℝ) < umin g Q := by exact_mod_cast humin1
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg0
  have hOmega : cardFactors (Q * e) = 1 + cardFactors g + cardFactors d' := by
    rw [cardFactors_mul hQ.ne_zero he.ne', cardFactors_apply_prime hQ, he',
      cardFactors_mul hg0.ne' hd'0.ne']
    ring
  have hm : ((g : ℝ) * umin g Q * Q) * m d' ≤ m (Q * e) := by
    have h1 : g * umin g Q * Q ≤ t * Q + 1 := by
      rw [hu]
      have := Nat.mul_le_mul_left g humin_le
      have := Nat.mul_le_mul_right Q this
      omega
    have h2 : (g * umin g Q * Q) * m d' ≤ m (Q * e) :=
      le_trans (Nat.mul_le_mul_right _ h1) hle
    exact_mod_cast h2
  rw [hOmega, pow_add, pow_add, pow_one]
  have hpos : (0 : ℝ) < (g : ℝ) * umin g Q * Q * m d' := by positivity
  have hw1 : 0 ≤ w * w ^ cardFactors g * w ^ cardFactors d' := by positivity
  calc w * w ^ cardFactors g * w ^ cardFactors d' / (m (Q * e) : ℝ)
      ≤ w * w ^ cardFactors g * w ^ cardFactors d' / ((g : ℝ) * umin g Q * Q * m d') :=
        div_le_div_of_nonneg_left hw1 hpos hm
    _ = _ := by field_simp

end Erdos456D

-- ===== D5.3: the per-scale decomposition

namespace Erdos456D

open Finset Erdos456 Erdos456StepC ArithmeticFunction

/-- Largest prime factor (`0` for `d = 1`). -/
def Pmax (d : ℕ) : ℕ := d.primeFactors.sup id

lemma Pmax_spec {d : ℕ} (hd : 2 ≤ d) :
    (Pmax d).Prime ∧ Pmax d ∣ d ∧ ∀ p, p.Prime → p ∣ d → p ≤ Pmax d := by
  have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨q, hq, hqe⟩ := exists_mem_eq_sup _ hne id
  have hPq : Pmax d = q := hqe
  refine ⟨hPq ▸ Nat.prime_of_mem_primeFactors hq, hPq ▸ Nat.dvd_of_mem_primeFactors hq, ?_⟩
  intro p hp hpd
  exact le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)

lemma smooth_iff {d y : ℕ} (hd : 1 ≤ d) : d.primeFactors ⊆ Nat.primesLE y ↔ Pmax d ≤ y := by
  constructor
  · intro h
    apply Finset.sup_le
    intro p hp
    exact (Nat.mem_primesLE.mp (h hp)).1
  · intro h p hp
    exact Nat.mem_primesLE.mpr ⟨(le_sup (f := id) hp).trans h, Nat.prime_of_mem_primeFactors hp⟩

/-- The summand `f(d) = w^Ω(d)/m(d)`. -/
noncomputable def fw (w : ℝ) (d : ℕ) : ℝ := w ^ cardFactors d / (m d : ℝ)

lemma fw_nonneg {w : ℝ} (hw : 0 ≤ w) (d : ℕ) : 0 ≤ fw w d := by unfold fw; positivity

lemma fw_one (w : ℝ) : fw w 1 = 1 := by simp [fw, m_one]

lemma fw_le {w : ℝ} (hw : 0 ≤ w) {d : ℕ} (hd : 0 < d) : fw w d ≤ w ^ cardFactors d / d := by
  unfold fw
  have h1 : (0 : ℝ) < d := by exact_mod_cast hd
  exact div_le_div_of_nonneg_left (by positivity) h1 (by exact_mod_cast le_m hd)

/-- **Case II, per term.** -/
theorem caseII_term {Q e : ℕ} (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hQ : Q.Prime) (he : 0 < e)
    (hle : Q ^ 2 * m (e / Nat.gcd e (Q - 1)) ≤ m (Q * e)) :
    ∃ g d', e = g * d' ∧ 1 ≤ g ∧ g ∣ Q - 1 ∧ 1 ≤ d' ∧
      fw w (Q * e) ≤ w * fw w d' * (1 / (Q : ℝ) ^ 2) := by
  set g := Nat.gcd e (Q - 1)
  set d' := e / g
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ he
  have hge : g ∣ e := Nat.gcd_dvd_left _ _
  have he' : e = g * d' := (Nat.mul_div_cancel' hge).symm
  have hd'0 : 0 < d' := Nat.div_pos (Nat.le_of_dvd he hge) hg0
  refine ⟨g, d', he', hg0, Nat.gcd_dvd_right _ _, hd'0, ?_⟩
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ.pos
  have hmd' : (0 : ℝ) < m d' := by exact_mod_cast (m_mem d' hd'0).1
  have hOmega : cardFactors (Q * e) = 1 + cardFactors g + cardFactors d' := by
    rw [cardFactors_mul hQ.ne_zero he.ne', cardFactors_apply_prime hQ, he',
      cardFactors_mul hg0.ne' hd'0.ne']
    ring
  have hm : ((Q : ℝ) ^ 2) * m d' ≤ m (Q * e) := by exact_mod_cast hle
  unfold fw
  rw [hOmega, pow_add, pow_add, pow_one]
  have hwg : w ^ cardFactors g ≤ 1 := pow_le_one₀ hw0 hw1
  calc w * w ^ cardFactors g * w ^ cardFactors d' / (m (Q * e) : ℝ)
      ≤ w * 1 * w ^ cardFactors d' / (m (Q * e) : ℝ) := by
        gcongr
    _ ≤ w * 1 * w ^ cardFactors d' / ((Q : ℝ) ^ 2 * m d') :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm
    _ = _ := by field_simp

/-- **D5.3: per-scale decomposition.** With `A` the primes in `(y, N]`:
`Σ_{T<d≤N} f(d) ≤ Σ_{T<d≤N, y-smooth} w^Ω(d)/d + (Σ_{Q∈A} 1/Q²)(Σ_{e≤N} w^Ω(e)/e)
   + (Σ_{d'≤N} f(d')) · w · (Σ_{g≤N} (w^Ω(g)/g) Σ_{Q∈A} 1/(umin(g,Q) Q) + Σ_{Q∈A} τ_N(Q-1)/Q²)`. -/
theorem scale_bound (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (T N y : ℕ) (hT : 1 ≤ T) :
    ∑ d ∈ (Icc 1 N).filter (fun d ↦ T < d), fw w d ≤
      ∑ d ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ Nat.primesLE y ∧ T < d),
          w ^ cardFactors d / (d : ℝ) +
        (∑ Q ∈ (Ioc y N).filter Nat.Prime, (1 : ℝ) / (Q : ℝ) ^ 2) *
          ∑ e ∈ Icc 1 N, w ^ cardFactors e / (e : ℝ) +
        (∑ d' ∈ Icc 1 N, fw w d') * w *
          (∑ g ∈ Icc 1 N, (w ^ cardFactors g / (g : ℝ)) *
              ∑ Q ∈ (Ioc y N).filter Nat.Prime, (1 : ℝ) / ((umin g Q : ℝ) * Q) +
            ∑ Q ∈ (Ioc y N).filter Nat.Prime,
              (((Icc 1 N).filter (fun g ↦ g ∣ Q - 1)).card : ℝ) * (1 / (Q : ℝ) ^ 2)) := by
  classical
  set A := (Ioc y N).filter Nat.Prime with hA
  set D := (Icc 1 N).filter (fun d ↦ T < d) with hD
  have hw0' := hw0.le
  -- split into smooth / non-smooth, then square / squarefree-at-Q
  rw [← sum_filter_add_sum_filter_not D (fun d ↦ d.primeFactors ⊆ Nat.primesLE y)]
  rw [← sum_filter_add_sum_filter_not (D.filter (fun d ↦ ¬ d.primeFactors ⊆ Nat.primesLE y))
    (fun d ↦ Pmax d ^ 2 ∣ d)]
  rw [add_assoc]
  apply _root_.add_le_add
  · -- smooth part
    calc ∑ d ∈ D.filter (fun d ↦ d.primeFactors ⊆ Nat.primesLE y), fw w d
        ≤ ∑ d ∈ D.filter (fun d ↦ d.primeFactors ⊆ Nat.primesLE y), w ^ cardFactors d / (d : ℝ) := by
          apply sum_le_sum
          intro d hd
          simp only [hD, mem_filter, mem_Icc] at hd
          exact fw_le hw0' (by omega)
      _ = _ := by
          rw [hD, filter_filter]
          congr 1
          ext d
          simp only [mem_filter]
          tauto
  apply _root_.add_le_add
  · -- square part
    have hsq : ∀ d ∈ (D.filter (fun d ↦ ¬ d.primeFactors ⊆ Nat.primesLE y)).filter
        (fun d ↦ Pmax d ^ 2 ∣ d), ∃ x ∈ A ×ˢ Icc 1 N, x.1 ^ 2 * x.2 = d ∧
          fw w d ≤ (1 / (x.1 : ℝ) ^ 2) * (w ^ cardFactors x.2 / (x.2 : ℝ)) := by
      intro d hd
      simp only [hD, mem_filter, mem_Icc] at hd
      obtain ⟨⟨⟨⟨hd1, hdN⟩, hTd⟩, hns⟩, hsqd⟩ := hd
      have hd2 : 2 ≤ d := by omega
      obtain ⟨hQp, hQd, hQmax⟩ := Pmax_spec hd2
      set Q := Pmax d
      have hQy : y < Q := by
        by_contra h
        exact hns ((smooth_iff (by omega)).mpr (not_lt.mp h))
      obtain ⟨e, he⟩ := hsqd
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · rw [h, mul_zero] at he; omega
        · exact h
      have hQ2 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQp.pos
      have heN : e ≤ N := by
        have : e ≤ Q ^ 2 * e := Nat.le_mul_of_pos_left e (by omega)
        omega
      have hQN : Q ≤ N := (Nat.le_of_dvd (by omega) hQd).trans hdN
      refine ⟨(Q, e), ?_, he.symm, ?_⟩
      · simp only [hA, mem_product, mem_filter, mem_Ioc, mem_Icc]
        exact ⟨⟨⟨hQy, hQN⟩, hQp⟩, he0, heN⟩
      · simp only
        refine (fw_le hw0' (by omega)).trans ?_
        rw [he, cardFactors_mul (by positivity) he0.ne', cardFactors_pow,
          cardFactors_apply_prime hQp, pow_add]
        have hw2 : w ^ (2 * 1) ≤ 1 := pow_le_one₀ hw0' hw1
        have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQp.pos
        have he0' : (0 : ℝ) < e := by exact_mod_cast he0
        push_cast
        calc w ^ (2 * 1) * w ^ cardFactors e / ((Q : ℝ) ^ 2 * e)
            ≤ 1 * w ^ cardFactors e / ((Q : ℝ) ^ 2 * e) := by gcongr
          _ = _ := by field_simp
    refine (sum_le_of_exists_inj (fun d ↦ fw w d)
      (fun x : ℕ × ℕ ↦ (1 / (x.1 : ℝ) ^ 2) * (w ^ cardFactors x.2 / (x.2 : ℝ)))
      (fun x ↦ x.1 ^ 2 * x.2) (fun x _ ↦ by positivity) hsq).trans ?_
    rw [sum_product, sum_mul]
    apply le_of_eq
    apply sum_congr rfl
    intro Q _
    rw [mul_sum]
  · -- Q exactly divides d: Cases I and II
    set H : ℕ × ℕ × ℕ → ℝ := fun x ↦
      w * (w ^ cardFactors x.2.1 / (x.2.1 : ℝ)) * fw w x.2.2 * (1 / ((umin x.2.1 x.1 : ℝ) * x.1)) +
        w * fw w x.2.2 * (if x.2.1 ∣ x.1 - 1 then 1 / (x.1 : ℝ) ^ 2 else 0) with hH
    have hHnn : ∀ x ∈ A ×ˢ (Icc 1 N ×ˢ Icc 1 N), 0 ≤ H x := by
      intro x _
      have := fw_nonneg hw0' x.2.2
      simp only [hH]
      apply add_nonneg
      · positivity
      · split_ifs <;> positivity
    have hcase : ∀ d ∈ (D.filter (fun d ↦ ¬ d.primeFactors ⊆ Nat.primesLE y)).filter
        (fun d ↦ ¬ Pmax d ^ 2 ∣ d), ∃ x ∈ A ×ˢ (Icc 1 N ×ˢ Icc 1 N), x.1 * x.2.1 * x.2.2 = d ∧
          fw w d ≤ H x := by
      intro d hd
      simp only [hD, mem_filter, mem_Icc] at hd
      obtain ⟨⟨⟨⟨hd1, hdN⟩, hTd⟩, hns⟩, hnsq⟩ := hd
      have hd2 : 2 ≤ d := by omega
      obtain ⟨hQp, hQd, hQmax⟩ := Pmax_spec hd2
      set Q := Pmax d with hQdef
      have hQy : y < Q := by
        by_contra h
        exact hns ((smooth_iff (by omega)).mpr (not_lt.mp h))
      have hQN : Q ≤ N := (Nat.le_of_dvd (by omega) hQd).trans hdN
      obtain ⟨e, hde⟩ := hQd
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · rw [h, mul_zero] at hde; omega
        · exact h
      have heN : e ≤ N := by
        have : e ≤ Q * e := Nat.le_mul_of_pos_left e hQp.pos
        omega
      have hQe : ¬ Q ∣ e := by
        rintro ⟨k, hk⟩
        apply hnsq
        exact ⟨k, by rw [hde, hk]; ring⟩
      have hmax : ∀ p, p.Prime → p ∣ e → p ≤ Q := fun p hp hpe ↦
        hQmax p hp (hde ▸ dvd_mul_of_dvd_right hpe Q)
      have hAQ : Q ∈ A := by
        simp only [hA, mem_filter, mem_Ioc]; exact ⟨⟨hQy, hQN⟩, hQp⟩
      rcases m_recursion hQp he0 hQe hmax with ⟨t, ht1, htp, hle⟩ | hle
      · obtain ⟨g, d', he', hg1, hd'1, _, _, hbound⟩ := caseI_term w hw0' hQp he0 ht1 htp hle
        have hgN : g ≤ e := Nat.le_of_dvd he0 ⟨d', he'⟩
        have hd'N : d' ≤ e := Nat.le_of_dvd he0 ⟨g, by rw [he']; ring⟩
        refine ⟨(Q, g, d'), ?_, by rw [hde, he']; ring, ?_⟩
        · simp only [mem_product, mem_Icc]; exact ⟨hAQ, ⟨hg1, by omega⟩, hd'1, by omega⟩
        · have h2 : 0 ≤ w * fw w d' * (if g ∣ Q - 1 then 1 / (Q : ℝ) ^ 2 else 0) := by
            have := fw_nonneg hw0' d'
            split_ifs <;> positivity
          have hb : fw w (Q * e) ≤ w * (w ^ cardFactors g / (g : ℝ)) * fw w d' *
              (1 / ((umin g Q : ℝ) * Q)) := hbound
          simp only [hH]
          rw [hde]
          linarith
      · obtain ⟨g, d', he', hg1, hgQ, hd'1, hbound⟩ := caseII_term w hw0' hw1 hQp he0 hle
        have hgN : g ≤ e := Nat.le_of_dvd he0 ⟨d', he'⟩
        have hd'N : d' ≤ e := Nat.le_of_dvd he0 ⟨g, by rw [he']; ring⟩
        refine ⟨(Q, g, d'), ?_, by rw [hde, he']; ring, ?_⟩
        · simp only [mem_product, mem_Icc]; exact ⟨hAQ, ⟨hg1, by omega⟩, hd'1, by omega⟩
        · have h1 : 0 ≤ w * (w ^ cardFactors g / (g : ℝ)) * fw w d' * (1 / ((umin g Q : ℝ) * Q)) := by
            have := fw_nonneg hw0' d'
            positivity
          simp only [hH, hgQ, if_true]
          rw [hde]
          linarith
    refine (sum_le_of_exists_inj (fun d ↦ fw w d) H (fun x ↦ x.1 * x.2.1 * x.2.2) hHnn hcase).trans ?_
    apply le_of_eq
    simp only [hH]
    rw [sum_add_distrib, sum_product, sum_product]
    -- first piece
    have e1 : ∑ Q ∈ A, ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
        w * (w ^ cardFactors x.1 / (x.1 : ℝ)) * fw w x.2 * (1 / ((umin x.1 Q : ℝ) * Q)) =
        (∑ d' ∈ Icc 1 N, fw w d') * w * ∑ g ∈ Icc 1 N, (w ^ cardFactors g / (g : ℝ)) *
          ∑ Q ∈ A, (1 : ℝ) / ((umin g Q : ℝ) * Q) := by
      have step : ∑ Q ∈ A, ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
          w * (w ^ cardFactors x.1 / (x.1 : ℝ)) * fw w x.2 * (1 / ((umin x.1 Q : ℝ) * Q)) =
          ∑ g ∈ Icc 1 N, ∑ d' ∈ Icc 1 N, ∑ Q ∈ A,
            w * (w ^ cardFactors g / (g : ℝ)) * fw w d' * (1 / ((umin g Q : ℝ) * Q)) := by
        simp_rw [sum_product]
        rw [sum_comm]
        exact sum_congr rfl (fun g _ ↦ sum_comm)
      rw [step]
      symm
      rw [mul_sum]
      apply sum_congr rfl; intro g _
      rw [sum_mul, sum_mul]
      apply sum_congr rfl; intro d' _
      rw [mul_sum, mul_sum]
      apply sum_congr rfl; intro Q _
      ring
    have e2 : ∑ Q ∈ A, ∑ x ∈ Icc 1 N ×ˢ Icc 1 N,
        w * fw w x.2 * (if x.1 ∣ Q - 1 then 1 / (Q : ℝ) ^ 2 else 0) =
        (∑ d' ∈ Icc 1 N, fw w d') * w *
          ∑ Q ∈ A, (((Icc 1 N).filter (fun g ↦ g ∣ Q - 1)).card : ℝ) * (1 / (Q : ℝ) ^ 2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro Q _
      rw [sum_product]
      have : ∀ g ∈ Icc 1 N, ∑ d' ∈ Icc 1 N, w * fw w d' * (if g ∣ Q - 1 then 1 / (Q : ℝ) ^ 2 else 0) =
          (∑ d' ∈ Icc 1 N, fw w d') * w * (if g ∣ Q - 1 then 1 / (Q : ℝ) ^ 2 else 0) := by
        intro g _
        rw [sum_mul, sum_mul]
        apply sum_congr rfl
        intro d' _
        ring
      rw [sum_congr rfl this, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    rw [e1, e2]
    ring

end Erdos456D


-- ===== D5.4a: elementary growth facts and the simplified prime-pair tail

namespace Erdos456D

open Finset

lemma lin_le_two_pow (m : ℕ) (hm : 8 ≤ m) : 18 * m + 18 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

lemma sum_Ico_inv_sq_le (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a : ℝ) - 1) - 1 / ((b : ℝ) - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have hb : (2 : ℝ) ≤ b := by exact_mod_cast (le_trans ha hab)
    have key : (1 : ℝ) / (b : ℝ) ^ 2 ≤ 1 / ((b : ℝ) - 1) - 1 / (((b + 1 : ℕ) : ℝ) - 1) := by
      push_cast
      rw [add_sub_cancel_right, div_sub_div _ _ (by linarith) (by linarith),
        div_le_div_iff₀ (by positivity) (by nlinarith)]
      nlinarith
    linarith

/-- For `k ≥ 144`, the sieve remainder per block is at most `1/k²`. -/
lemma Rk_le (k : ℕ) (hk : 144 ≤ k) :
    (((2 : ℝ) ^ (k / 8)) ^ 4 * (1 + Real.log (((2 : ℝ) ^ (k / 8)) ^ 4)) ^ 6 +
        ((2 : ℝ) ^ (k / 8) + 1)) / 2 ^ k ≤ 1 / (k : ℝ) ^ 2 := by
  set w := k / 8 with hw
  have hkR : (144 : ℝ) ≤ k := by exact_mod_cast hk
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlog : Real.log (((2 : ℝ) ^ w) ^ 4) ≤ k := by
    rw [← pow_mul, Real.log_pow]
    have : ((w * 4 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : w * 4 ≤ k)
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc ((w * 4 : ℕ) : ℝ) * Real.log 2 ≤ (w * 4 : ℕ) * 1 := by gcongr
      _ ≤ k := by linarith
  have hlog0 : 0 ≤ Real.log (((2 : ℝ) ^ w) ^ 4) := Real.log_nonneg (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  set h := k / 2 with hh
  have h4 : ((2 : ℝ) ^ w) ^ 4 ≤ 2 ^ h := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h1 : (2 : ℝ) ^ w + 1 ≤ 2 * 2 ^ h := by
    have : (2 : ℝ) ^ w ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
    linarith
  have hk1 : (1 : ℝ) ≤ (1 + k) ^ 6 := one_le_pow₀ (by linarith)
  have hR : ((2 : ℝ) ^ w) ^ 4 * (1 + Real.log (((2 : ℝ) ^ w) ^ 4)) ^ 6 + ((2 : ℝ) ^ w + 1) ≤
      2 ^ h * (3 * (1 + k) ^ 6) := by
    have : (1 + Real.log (((2 : ℝ) ^ w) ^ 4)) ^ 6 ≤ (1 + k) ^ 6 := by gcongr
    have hp : (0 : ℝ) ≤ 2 ^ h := by positivity
    nlinarith [mul_le_mul h4 this (by positivity) hp]
  -- `3 k² (1+k)^6 ≤ (1+k)^9 ≤ 2^h`
  set m := k / 18 with hm
  have hm8 : 8 ≤ m := by omega
  have hlin := lin_le_two_pow m hm8
  have hkm : ((1 + k : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (by omega : 1 + k ≤ 2 ^ m)
  push_cast at hkm
  have h9 : (1 + (k : ℝ)) ^ 9 ≤ 2 ^ h := by
    calc (1 + (k : ℝ)) ^ 9 ≤ ((2 : ℝ) ^ m) ^ 9 := by gcongr
      _ = 2 ^ (m * 9) := by rw [← pow_mul]
      _ ≤ 2 ^ h := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpoly : 3 * (k : ℝ) ^ 2 * (1 + (k : ℝ)) ^ 6 ≤ (1 + (k : ℝ)) ^ 9 := by
    have : 3 * (k : ℝ) ^ 2 ≤ (1 + (k : ℝ)) ^ 3 := by nlinarith
    calc 3 * (k : ℝ) ^ 2 * (1 + (k : ℝ)) ^ 6 ≤ (1 + (k : ℝ)) ^ 3 * (1 + (k : ℝ)) ^ 6 := by gcongr
      _ = (1 + (k : ℝ)) ^ 9 := by ring
  have h2k : (2 : ℝ) ^ k ≥ 2 ^ h * 2 ^ h := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hpos : (0 : ℝ) < 2 ^ h := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (((2 : ℝ) ^ w) ^ 4 * (1 + Real.log (((2 : ℝ) ^ w) ^ 4)) ^ 6 + ((2 : ℝ) ^ w + 1)) * (k : ℝ) ^ 2
      ≤ 2 ^ h * (3 * (1 + k) ^ 6) * (k : ℝ) ^ 2 := by gcongr
    _ = 2 ^ h * (3 * (k : ℝ) ^ 2 * (1 + k) ^ 6) := by ring
    _ ≤ 2 ^ h * 2 ^ h := by gcongr; linarith
    _ ≤ 1 * 2 ^ k := by linarith

/-- **Simplified prime-pair tail.** For `c ≥ 1` and `144 ≤ a ≤ b`:
`Σ_{2^a < Q ≤ 2^b, Q, cQ+1 prime} 1/Q ≤ 10⁴ F(6c)² / a`. -/
theorem tail_simple (c a b : ℕ) (hc : 1 ≤ c) (ha : 144 ≤ a) (hab : a ≤ b) :
    (∑ Q ∈ (Ioc (2 ^ a) (2 ^ b)).filter (fun x ↦ x.Prime ∧ (c * x + 1).Prime), (1 / (Q : ℝ))) ≤
      10000 * Erdos456TwoForm.F (6 * c) ^ 2 / a := by
  have hE0 : 6 * c ≠ 0 := by omega
  have hT := Erdos456XForm.tail_bound c (6 * c) a b (dvd_mul_right 6 c) hE0 (dvd_mul_left c 6) hc
    (by omega) hab
  refine hT.trans ?_
  have hF1 : 1 ≤ Erdos456TwoForm.F (6 * c) := by
    unfold Erdos456TwoForm.F
    have h1 : (1 : ℕ) ∈ (6 * c).divisors := Nat.one_mem_divisors.mpr hE0
    calc (1 : ℝ) = 1 / ((1 : ℕ).totient : ℝ) := by simp
      _ ≤ _ := single_le_sum (f := fun e ↦ (1 : ℝ) / e.totient) (fun e _ ↦ by positivity) h1
  set F := Erdos456TwoForm.F (6 * c)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  have hterm : ∀ k ∈ Ico a b, (9 / 2) * F ^ 2 / (((k / 8 : ℕ) : ℝ) * Real.log 2) ^ 2 +
      (((2 : ℝ) ^ (k / 8)) ^ 4 * (1 + Real.log (((2 : ℝ) ^ (k / 8)) ^ 4)) ^ 6 +
        ((2 : ℝ) ^ (k / 8) + 1)) / 2 ^ k ≤ (4608 * F ^ 2 + 1) * (1 / (k : ℝ) ^ 2) := by
    intro k hk
    simp only [mem_Ico] at hk
    have hk8 : (k : ℝ) ≤ 16 * ((k / 8 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 16 * (k / 8))
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hden : (k : ℝ) ^ 2 / 1024 ≤ (((k / 8 : ℕ) : ℝ) * Real.log 2) ^ 2 := by
      have : (k : ℝ) / 32 ≤ ((k / 8 : ℕ) : ℝ) * Real.log 2 := by nlinarith
      have h0 : 0 ≤ (k : ℝ) / 32 := by positivity
      calc (k : ℝ) ^ 2 / 1024 = ((k : ℝ) / 32) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have h1 : (9 / 2) * F ^ 2 / (((k / 8 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ 4608 * F ^ 2 * (1 / (k : ℝ) ^ 2) := by
      calc (9 / 2) * F ^ 2 / (((k / 8 : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (9 / 2) * F ^ 2 / ((k : ℝ) ^ 2 / 1024) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = _ := by field_simp; ring
    have h2 := Rk_le k (by omega)
    nlinarith [h1, h2]
  calc _ ≤ ∑ k ∈ Ico a b, (4608 * F ^ 2 + 1) * (1 / (k : ℝ) ^ 2) := sum_le_sum hterm
    _ = (4608 * F ^ 2 + 1) * ∑ k ∈ Ico a b, (1 / (k : ℝ) ^ 2) := by rw [mul_sum]
    _ ≤ (4608 * F ^ 2 + 1) * (2 / a) := by
        gcongr
        have hs := sum_Ico_inv_sq_le a b (by omega) hab
        have haR : (144 : ℝ) ≤ a := by exact_mod_cast ha
        have hb : (0 : ℝ) ≤ 1 / ((b : ℝ) - 1) := by
          have : (144 : ℝ) ≤ b := by exact_mod_cast (le_trans ha hab)
          apply div_nonneg zero_le_one; linarith
        have : 1 / ((a : ℝ) - 1) ≤ 2 / a := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        linarith
    _ ≤ 10000 * F ^ 2 / a := by
        have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
        rw [mul_div_assoc', div_le_div_iff_of_pos_right haR]
        nlinarith

end Erdos456D


-- ===== D5.4b: the four term estimates

namespace Erdos456D

open Finset ArithmeticFunction Erdos456Mertens

lemma u_sq_le {p : ℕ} (hp : 2 ≤ p) : Erdos456Avg.u p ^ 2 ≤ 1 + 16 / (p : ℝ) := by
  unfold Erdos456Avg.u
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hq : (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 4 / p := by
    rw [div_le_div_iff₀ h1 (by linarith)]; nlinarith
  have hq0 : 0 ≤ (p : ℝ) / ((p : ℝ) - 1) ^ 2 := by positivity
  have h16 : 16 / (p : ℝ) ^ 2 ≤ 8 / p := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  calc (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) ^ 2 ≤ (1 + 4 / p) ^ 2 := by gcongr
    _ = 1 + 8 / p + 16 / (p : ℝ) ^ 2 := by field_simp; ring
    _ ≤ 1 + 16 / p := by
        have : (16 : ℝ) / p = 2 * (8 / p) := by ring
        linarith

lemma U_sq_eq (v : ℕ) : Erdos456Avg.U v ^ 2 = ∏ p ∈ v.primeFactors, Erdos456Avg.u p ^ 2 := by
  rw [Erdos456Avg.U, prod_pow]

lemma sum_wU_sq_le (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (N : ℕ) :
    ∑ g ∈ Icc 1 N, (w ^ cardFactors g / (g : ℝ)) * Erdos456Avg.U g ^ 2 ≤ Real.exp (34 + w * S N) := by
  have h := weighted_sum_le w hw0 hw1 N (fun p ↦ Erdos456Avg.u p ^ 2) (fun p ↦ by positivity)
    (fun p hp ↦ u_sq_le hp.two_le)
  refine le_trans (le_of_eq ?_) h
  apply sum_congr rfl
  intro g _
  rw [U_sq_eq]; ring

lemma sum_w_le (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (N : ℕ) :
    ∑ g ∈ Icc 1 N, w ^ cardFactors g / (g : ℝ) ≤ Real.exp (34 + w * S N) := by
  have h := weighted_sum_le w hw0 hw1 N (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun p hp ↦ by have : (0 : ℝ) ≤ 16 / p := by positivity
                   linarith)
  simpa using h

lemma sum_U_sq_le (V : ℕ) :
    ∑ v ∈ Icc 1 V, (1 / (v : ℝ)) * Erdos456Avg.U v ^ 2 ≤ Real.exp (34 + S V) := by
  have h := sum_wU_sq_le 1 one_pos le_rfl V
  simpa using h

lemma F_le_U' {n : ℕ} (hn : n ≠ 0) : Erdos456TwoForm.F n ≤ Erdos456Avg.U n :=
  Erdos456Avg.F_le_U hn

lemma F_nonneg' (n : ℕ) : 0 ≤ Erdos456TwoForm.F n := by
  unfold Erdos456TwoForm.F
  exact sum_nonneg (fun e _ ↦ by positivity)

/-- **Case I estimate.** -/
theorem caseI_bound (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (a b V : ℕ) (ha : 144 ≤ a) (hab : a ≤ b)
    (hV : 1 ≤ V) :
    ∑ g ∈ Icc 1 (2 ^ b), (w ^ cardFactors g / (g : ℝ)) *
        ∑ Q ∈ (Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime, (1 : ℝ) / ((umin g Q : ℝ) * Q) ≤
      Real.exp (34 + w * S (2 ^ b)) *
        (10000 * Erdos456Avg.U 6 ^ 2 * Real.exp (34 + S V) / a +
          (∑ Q ∈ (Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime, (1 : ℝ) / Q) / V) := by
  classical
  set A := (Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime with hA
  set X := 10000 * Erdos456Avg.U 6 ^ 2 * Real.exp (34 + S V) / a with hX
  set Y := (∑ Q ∈ A, (1 : ℝ) / Q) / V with hY
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV
  have inner : ∀ g ∈ Icc 1 (2 ^ b), ∑ Q ∈ A, (1 : ℝ) / ((umin g Q : ℝ) * Q) ≤
      X * Erdos456Avg.U g ^ 2 + Y := by
    intro g hg
    have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
    set Ag := A.filter (fun Q ↦ 1 ≤ umin g Q) with hAg
    have hsplit : ∑ Q ∈ A, (1 : ℝ) / ((umin g Q : ℝ) * Q) =
        ∑ Q ∈ Ag, (1 : ℝ) / ((umin g Q : ℝ) * Q) := by
      rw [hAg]
      symm
      apply sum_filter_of_ne
      intro Q _ hne
      by_contra h
      have : umin g Q = 0 := by omega
      simp [this] at hne
    have hu : ∀ Q ∈ Ag, 1 ≤ umin g Q ∧ (g * umin g Q * Q + 1).Prime := by
      intro Q hQ
      have h1 := (mem_filter.mp hQ).2
      have hne : ({u | 1 ≤ u ∧ (g * u * Q + 1).Prime} : Set ℕ).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [umin, hne] at h1
      exact ⟨h1, (Nat.sInf_mem hne).2⟩
    have hus := u_split Ag (umin g) g V hV hu
    rw [hsplit]
    refine hus.trans (_root_.add_le_add ?_ ?_)
    · have hU6 : 0 ≤ Erdos456Avg.U 6 := Erdos456Avg.U_nonneg 6
      have hUg : 0 ≤ Erdos456Avg.U g := Erdos456Avg.U_nonneg g
      calc ∑ v ∈ Icc 1 V, (1 / (v : ℝ)) *
            ∑ Q ∈ Ag.filter (fun Q ↦ (g * v * Q + 1).Prime), (1 : ℝ) / Q
          ≤ ∑ v ∈ Icc 1 V, (1 / (v : ℝ)) *
              (10000 * (Erdos456Avg.U 6 * (Erdos456Avg.U g * Erdos456Avg.U v)) ^ 2 / a) := by
            apply sum_le_sum
            intro v hv
            have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsub : Ag.filter (fun Q ↦ (g * v * Q + 1).Prime) ⊆
                (Ioc (2 ^ a) (2 ^ b)).filter (fun x ↦ x.Prime ∧ ((g * v) * x + 1).Prime) := by
              intro Q hQ
              simp only [hAg, hA, mem_filter] at hQ ⊢
              exact ⟨hQ.1.1.1, hQ.1.1.2, hQ.2⟩
            have hT := tail_simple (g * v) a b (Nat.one_le_iff_ne_zero.mpr
              (Nat.mul_ne_zero (by omega) (by omega))) ha hab
            have hF : Erdos456TwoForm.F (6 * (g * v)) ≤
                Erdos456Avg.U 6 * (Erdos456Avg.U g * Erdos456Avg.U v) := by
              calc Erdos456TwoForm.F (6 * (g * v)) ≤ Erdos456Avg.U (6 * (g * v)) :=
                    F_le_U' (by positivity)
                _ ≤ Erdos456Avg.U 6 * Erdos456Avg.U (g * v) := Erdos456Avg.U_mul_le (by norm_num) (by positivity)
                _ ≤ Erdos456Avg.U 6 * (Erdos456Avg.U g * Erdos456Avg.U v) := by
                    gcongr
                    exact Erdos456Avg.U_mul_le (by omega) (by omega)
            have hF2 : Erdos456TwoForm.F (6 * (g * v)) ^ 2 ≤
                (Erdos456Avg.U 6 * (Erdos456Avg.U g * Erdos456Avg.U v)) ^ 2 :=
              pow_le_pow_left₀ (F_nonneg' _) hF 2
            calc ∑ Q ∈ Ag.filter (fun Q ↦ (g * v * Q + 1).Prime), (1 : ℝ) / Q
                ≤ ∑ Q ∈ (Ioc (2 ^ a) (2 ^ b)).filter (fun x ↦ x.Prime ∧ ((g * v) * x + 1).Prime),
                    (1 : ℝ) / Q :=
                  sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
              _ ≤ 10000 * Erdos456TwoForm.F (6 * (g * v)) ^ 2 / a := hT
              _ ≤ _ := by gcongr
        _ = 10000 * Erdos456Avg.U 6 ^ 2 * Erdos456Avg.U g ^ 2 / a *
              ∑ v ∈ Icc 1 V, (1 / (v : ℝ)) * Erdos456Avg.U v ^ 2 := by
            rw [mul_sum]
            apply sum_congr rfl
            intro v _
            ring
        _ ≤ 10000 * Erdos456Avg.U 6 ^ 2 * Erdos456Avg.U g ^ 2 / a * Real.exp (34 + S V) := by
            gcongr
            exact sum_U_sq_le V
        _ = X * Erdos456Avg.U g ^ 2 := by rw [hX]; ring
    · calc (1 / (V : ℝ)) * ∑ Q ∈ Ag, (1 : ℝ) / Q ≤ (1 / (V : ℝ)) * ∑ Q ∈ A, (1 : ℝ) / Q :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity))
              (by positivity)
        _ = Y := by rw [hY]; ring
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; exact div_nonneg (sum_nonneg (fun _ _ ↦ by positivity)) hVR.le
  calc ∑ g ∈ Icc 1 (2 ^ b), (w ^ cardFactors g / (g : ℝ)) * ∑ Q ∈ A, (1 : ℝ) / ((umin g Q : ℝ) * Q)
      ≤ ∑ g ∈ Icc 1 (2 ^ b), (w ^ cardFactors g / (g : ℝ)) * (X * Erdos456Avg.U g ^ 2 + Y) := by
        apply sum_le_sum
        intro g hg
        exact mul_le_mul_of_nonneg_left (inner g hg) (by positivity)
    _ = X * ∑ g ∈ Icc 1 (2 ^ b), (w ^ cardFactors g / (g : ℝ)) * Erdos456Avg.U g ^ 2 +
          Y * ∑ g ∈ Icc 1 (2 ^ b), w ^ cardFactors g / (g : ℝ) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro g _
        ring
    _ ≤ X * Real.exp (34 + w * S (2 ^ b)) + Y * Real.exp (34 + w * S (2 ^ b)) := by
        gcongr
        · exact sum_wU_sq_le w hw0 hw1 _
        · exact sum_w_le w hw0 hw1 _
    _ = _ := by ring

end Erdos456D


-- ===== D5.4c: smooth, square and Case II estimates

namespace Erdos456D

open Finset ArithmeticFunction Erdos456Mertens

/-- **Smooth estimate** (Rankin with `σ = 1/a`). -/
theorem smooth_bound (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) (t a N : ℕ) (ha : 1 ≤ a)
    (hyN : 2 ^ a ≤ N) :
    ∑ d ∈ (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ Nat.primesLE (2 ^ a) ∧ 2 ^ t < d),
        w ^ cardFactors d / (d : ℝ) ≤
      (2 : ℝ) ^ (-((t : ℝ) / a)) * Real.exp (2 * S (2 ^ a)) := by
  set σ : ℝ := (a : ℝ)⁻¹ with hσ
  have haR : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hσ0 : 0 ≤ σ := by positivity
  have hpσ : ∀ p ∈ Nat.primesLE (2 ^ a), (p : ℝ) ^ σ ≤ 2 := by
    intro p hp
    have hpy : (p : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
    calc (p : ℝ) ^ σ ≤ ((2 : ℝ) ^ a) ^ σ := Real.rpow_le_rpow (by positivity) hpy hσ0
      _ = 2 := Real.pow_rpow_inv_natCast (by norm_num) (by omega)
  have hr : ∀ p ∈ Nat.primesLE (2 ^ a), w * (p : ℝ) ^ (σ - 1) ≤ 1 / p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    rw [Real.rpow_sub_one hp0.ne', mul_div_assoc', div_le_div_iff_of_pos_right hp0]
    have := hpσ p hp
    nlinarith [Real.rpow_nonneg hp0.le σ]
  have hp2 : ∀ p ∈ Nat.primesLE (2 ^ a), (1 : ℝ) / p ≤ 1 / 2 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact one_div_le_one_div_of_le (by norm_num) this
  have hr1 : ∀ p ∈ Nat.primesLE (2 ^ a), w * (p : ℝ) ^ (σ - 1) < 1 := by
    intro p hp
    linarith [hr p hp, hp2 p hp]
  have hR := rankin w σ hw0.le hσ0 (2 ^ t) N (2 ^ a) (Nat.one_le_two_pow) hyN hr1
  refine hR.trans ?_
  apply mul_le_mul
  · apply le_of_eq
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hσ]
    congr 1
    field_simp
  · calc ∏ p ∈ Nat.primesLE (2 ^ a), (1 + w * (p : ℝ) ^ (σ - 1) / (1 - w * (p : ℝ) ^ (σ - 1)))
        ≤ ∏ p ∈ Nat.primesLE (2 ^ a), Real.exp (2 * (1 / (p : ℝ))) := by
          apply prod_le_prod₀
          · intro p hp
            have h1 := hr1 p hp
            have : 0 ≤ w * (p : ℝ) ^ (σ - 1) / (1 - w * (p : ℝ) ^ (σ - 1)) := by
              apply div_nonneg (by positivity); linarith
            linarith
          · intro p hp
            set r := w * (p : ℝ) ^ (σ - 1)
            have hr0 : 0 ≤ r := by positivity
            have hrp := hr p hp
            have h12 := hp2 p hp
            have hden : (1 / 2 : ℝ) ≤ 1 - r := by linarith
            have : r / (1 - r) ≤ 2 * r := by
              rw [div_le_iff₀ (by linarith)]; nlinarith
            calc 1 + r / (1 - r) ≤ 2 * (1 / (p : ℝ)) + 1 := by linarith
              _ ≤ _ := Real.add_one_le_exp _
      _ = Real.exp (2 * S (2 ^ a)) := by rw [← Real.exp_sum, ← mul_sum, S]
  · exact prod_nonneg (fun p hp ↦ by
      have h1 := hr1 p hp
      have : 0 ≤ w * (p : ℝ) ^ (σ - 1) / (1 - w * (p : ℝ) ^ (σ - 1)) := by
        apply div_nonneg (by positivity); linarith
      linarith)
  · positivity

lemma sum_Ioc_inv_sq_le (y N : ℕ) (hy : 1 ≤ y) : ∑ n ∈ Ioc y N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / y := by
  rcases le_or_gt y N with hyN | hyN
  · have key : ∑ n ∈ Ioc y N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / y - 1 / N := by
      induction N, hyN using Nat.le_induction with
      | base => simp
      | succ N hN ih =>
        rw [sum_Ioc_succ_top hN]
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans hy hN)
        push_cast
        have : (1 : ℝ) / ((N : ℝ) + 1) ^ 2 ≤ 1 / N - 1 / (N + 1) := by
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · rw [Ioc_eq_empty (by omega), sum_empty]; positivity

/-- **Square estimate.** -/
theorem square_bound (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (y N : ℕ) (hy : 1 ≤ y) :
    (∑ Q ∈ (Ioc y N).filter Nat.Prime, (1 : ℝ) / (Q : ℝ) ^ 2) *
        ∑ e ∈ Icc 1 N, w ^ cardFactors e / (e : ℝ) ≤ (1 / (y : ℝ)) * Real.exp (34 + S N) := by
  have hS0 : 0 ≤ S N := sum_nonneg (fun _ _ ↦ by positivity)
  apply mul_le_mul
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans
      (sum_Ioc_inv_sq_le y N hy)
  · refine (sum_w_le w hw0 hw1 N).trans ?_
    apply Real.exp_le_exp.mpr
    nlinarith
  · exact sum_nonneg (fun _ _ ↦ by positivity)
  · positivity

/-- **Case II estimate.** -/
theorem caseII_bound (y N : ℕ) (hy : 1 ≤ y) :
    ∑ Q ∈ (Ioc y N).filter Nat.Prime,
        (((Icc 1 N).filter (fun g ↦ g ∣ Q - 1)).card : ℝ) * (1 / (Q : ℝ) ^ 2) ≤
      (2 / Real.sqrt y) * ∑ Q ∈ (Ioc y N).filter Nat.Prime, (1 : ℝ) / Q := by
  rw [mul_sum]
  apply sum_le_sum
  intro Q hQ
  simp only [mem_filter, mem_Ioc] at hQ
  obtain ⟨⟨hyQ, _⟩, hQp⟩ := hQ
  have hQ2 := hQp.two_le
  have hcard : (((Icc 1 N).filter (fun g ↦ g ∣ Q - 1)).card : ℝ) ≤ 2 * Real.sqrt Q := by
    have h1 : ((Icc 1 N).filter (fun g ↦ g ∣ Q - 1)).card ≤ (Q - 1).divisors.card := by
      apply card_le_card
      intro g hg
      simp only [mem_filter] at hg
      exact Nat.mem_divisors.mpr ⟨hg.2, by omega⟩
    have h2 := card_divisors_le_two_sqrt (Q - 1)
    have h3 : Real.sqrt ((Q - 1 : ℕ) : ℝ) ≤ Real.sqrt Q :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le Q 1)
    calc (((Icc 1 N).filter (fun g ↦ g ∣ Q - 1)).card : ℝ) ≤ ((Q - 1).divisors.card : ℝ) := by
          exact_mod_cast h1
      _ ≤ 2 * Real.sqrt ((Q - 1 : ℕ) : ℝ) := h2
      _ ≤ 2 * Real.sqrt Q := by linarith
  set s := Real.sqrt (Q : ℝ) with hs
  set r := Real.sqrt (y : ℝ) with hr
  have hQs : (Q : ℝ) = s ^ 2 := by rw [hs, Real.sq_sqrt (by positivity)]
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hy)
  have hrs : r ≤ s := Real.sqrt_le_sqrt (by exact_mod_cast hyQ.le)
  have hs0 : 0 < s := lt_of_lt_of_le hr0 hrs
  calc (((Icc 1 N).filter (fun g ↦ g ∣ Q - 1)).card : ℝ) * (1 / (Q : ℝ) ^ 2)
      ≤ 2 * s * (1 / (Q : ℝ) ^ 2) := by gcongr
    _ = 2 / (s ^ 3) := by rw [hQs]; field_simp
    _ ≤ 2 / r * (1 / (Q : ℝ)) := by
        rw [hQs, _root_.div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hrs (sq_nonneg s)]

end Erdos456D


-- ===== D5.5a: S at powers of two, and growth facts

namespace Erdos456D

open Finset Erdos456Mertens

lemma log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; norm_num at this; linarith

lemma C2_ge : 1 ≤ C2 := by
  unfold C2
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hll : Real.log (Real.log 2) < 0 := Real.log_neg h2 log_two_lt_one
  rw [h4]
  have : 2 * (2 * Real.log 2) / Real.log 2 = 4 := by field_simp; ring
  linarith

lemma S_nonneg (N : ℕ) : 0 ≤ S N := sum_nonneg (fun _ _ ↦ by positivity)

lemma S_pow_le (m : ℕ) (hm : 1 ≤ m) : S (2 ^ m) ≤ Real.log m + C2 := by
  have h := S_le (2 ^ m) (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.log ((2 ^ m : ℕ) : ℝ) = m * Real.log 2 := by push_cast; rw [Real.log_pow]
  rw [e] at h
  have : Real.log (m * Real.log 2) ≤ Real.log m :=
    Real.log_le_log (by positivity) (by nlinarith [log_two_lt_one])
  unfold C2
  linarith

lemma S_pow_ge (m : ℕ) (hm : 1 ≤ m) :
    Real.log m + Real.log (Real.log 2) - 2 ≤ S (2 ^ m) := by
  have h := S_ge (2 ^ m) Nat.one_le_two_pow
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (m : ℝ) * Real.log 2 ≤ Real.log ((2 ^ m + 1 : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  have h2 : Real.log (m * Real.log 2) ≤ Real.log (Real.log ((2 ^ m + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_mul hm0.ne' hl2.ne'] at h2
  linarith

lemma sum_Ioc_primes_eq (y N : ℕ) (hyN : y ≤ N) :
    ∑ Q ∈ (Ioc y N).filter Nat.Prime, (1 : ℝ) / Q = S N - S y := by
  classical
  have hunion : Nat.primesLE N = Nat.primesLE y ∪ (Ioc y N).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpN, hp⟩
      by_cases hpy : p ≤ y
      · exact Or.inl ⟨hpy, hp⟩
      · exact Or.inr ⟨⟨by omega, hpN⟩, hp⟩
    · rintro (⟨hpy, hp⟩ | ⟨⟨_, hpN⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨hpN, hp⟩
  have hdisj : Disjoint (Nat.primesLE y) ((Ioc y N).filter Nat.Prime) := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc] at hp hp'
    omega
  unfold S
  rw [hunion, sum_union hdisj]
  ring

/-- `7 i + 8 ≤ 2^(i-4)` for `i ≥ 12`. -/
lemma lin_le_two_pow' (i : ℕ) (hi : 12 ≤ i) : 7 * i + 8 ≤ 2 ^ (i - 4) := by
  have := lin_le_two_pow (i - 4) (by omega)
  omega

end Erdos456D


-- ===== D5.5b: the combined scale inequality

namespace Erdos456D

open Finset ArithmeticFunction Erdos456Mertens

/-- Partial sums `Z(N) = Σ_{d ≤ N} f(d)`. -/
noncomputable def Z (w : ℝ) (N : ℕ) : ℝ := ∑ d ∈ Icc 1 N, fw w d

lemma Z_mono {w : ℝ} (hw : 0 ≤ w) {M N : ℕ} (h : M ≤ N) : Z w M ≤ Z w N :=
  sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl h) (fun d _ _ ↦ fw_nonneg hw d)

lemma Z_split (w : ℝ) {T N : ℕ} (hTN : T ≤ N) :
    Z w N = Z w T + ∑ d ∈ (Icc 1 N).filter (fun d ↦ T < d), fw w d := by
  unfold Z
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun d ↦ T < d), add_comm]
  congr 1
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext d
  simp only [mem_filter, mem_Icc, not_lt]
  omega

/-- **Scale inequality.** -/
theorem scale_ineq (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) (t a b V : ℕ) (ha : 144 ≤ a)
    (hab : a ≤ b) (hV : 1 ≤ V) :
    ∑ d ∈ (Icc 1 (2 ^ b)).filter (fun d ↦ 2 ^ t < d), fw w d ≤
      ((2 : ℝ) ^ (-((t : ℝ) / a)) * Real.exp (2 * S (2 ^ a)) +
          (1 / ((2 ^ a : ℕ) : ℝ)) * Real.exp (34 + S (2 ^ b))) +
        Z w (2 ^ b) * (w * (Real.exp (34 + w * S (2 ^ b)) *
            (10000 * Erdos456Avg.U 6 ^ 2 * Real.exp (34 + S V) / a +
              (S (2 ^ b) - S (2 ^ a)) / V) +
          (2 / Real.sqrt ((2 ^ a : ℕ) : ℝ)) * (S (2 ^ b) - S (2 ^ a)))) := by
  have hw1 : w ≤ 1 := by linarith
  have hab' : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have hSB := scale_bound w hw0 hw1 (2 ^ t) (2 ^ b) (2 ^ a) Nat.one_le_two_pow
  have hsm := smooth_bound w hw0 hw t a (2 ^ b) (by omega) hab'
  have hsq := square_bound w hw0 hw1 (2 ^ a) (2 ^ b) Nat.one_le_two_pow
  have hI := caseI_bound w hw0 hw1 a b V ha hab hV
  have hII := caseII_bound (2 ^ a) (2 ^ b) Nat.one_le_two_pow
  rw [sum_Ioc_primes_eq _ _ hab'] at hI hII
  have hZ0 : 0 ≤ Z w (2 ^ b) := sum_nonneg (fun d _ ↦ fw_nonneg hw0.le d)
  refine hSB.trans ?_
  have hZ : ∑ d' ∈ Icc 1 (2 ^ b), fw w d' = Z w (2 ^ b) := rfl
  rw [hZ]
  have hγ : w * (∑ g ∈ Icc 1 (2 ^ b), (w ^ cardFactors g / (g : ℝ)) *
          ∑ Q ∈ (Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime, (1 : ℝ) / ((umin g Q : ℝ) * Q) +
        ∑ Q ∈ (Ioc (2 ^ a) (2 ^ b)).filter Nat.Prime,
          (((Icc 1 (2 ^ b)).filter (fun g ↦ g ∣ Q - 1)).card : ℝ) * (1 / (Q : ℝ) ^ 2)) ≤
      w * (Real.exp (34 + w * S (2 ^ b)) *
            (10000 * Erdos456Avg.U 6 ^ 2 * Real.exp (34 + S V) / a +
              (S (2 ^ b) - S (2 ^ a)) / V) +
          (2 / Real.sqrt ((2 ^ a : ℕ) : ℝ)) * (S (2 ^ b) - S (2 ^ a))) := by
    apply mul_le_mul_of_nonneg_left _ hw0.le
    exact _root_.add_le_add hI hII
  have := mul_le_mul_of_nonneg_left hγ hZ0
  nlinarith [hsm, hsq, this]

end Erdos456D


-- ===== D5.5c: specializing the scales

namespace Erdos456D

open Finset Erdos456Mertens

noncomputable def E1 : ℝ := Real.exp (34 + C2 / 2)
noncomputable def E2 : ℝ := 10000 * Erdos456Avg.U 6 ^ 2 * Real.exp (34 + C2)
noncomputable def C3 : ℝ := C2 + 2 - Real.log (Real.log 2)
noncomputable def Kc : ℝ := Real.exp (2 * C2) + Real.exp (34 + C2) + E1 * E2 + 4 * E1 * C3 + 2 * C3

lemma C3_ge : 1 ≤ C3 := by
  unfold C3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := Real.log_neg hl2 log_two_lt_one
  have := C2_ge
  linarith

lemma exp_two_mul_log (x : ℝ) (hx : 0 < x) : Real.exp (2 * Real.log x) = x ^ 2 := by
  rw [show 2 * Real.log x = Real.log x + Real.log x by ring, Real.exp_add, Real.exp_log hx]; ring

lemma pow_two_cast (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl

lemma alpha1_le (i : ℕ) (hi : 12 ≤ i) :
    (2 : ℝ) ^ (-(((2 ^ (4 * i) : ℕ) : ℝ) / ((2 ^ (3 * i + 4) : ℕ) : ℝ))) *
        Real.exp (2 * S (2 ^ (2 ^ (3 * i + 4)))) ≤ Real.exp (2 * C2) / 2 ^ i := by
  have e1 : ((2 ^ (4 * i) : ℕ) : ℝ) / ((2 ^ (3 * i + 4) : ℕ) : ℝ) = ((2 ^ (i - 4) : ℕ) : ℝ) := by
    rw [div_eq_iff (by positivity)]
    norm_cast
    rw [← pow_add]; congr 1; omega
  rw [e1, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hS := S_pow_le (2 ^ (3 * i + 4)) Nat.one_le_two_pow
  have ha0 : (0 : ℝ) < ((2 ^ (3 * i + 4) : ℕ) : ℝ) := by positivity
  have hE : Real.exp (2 * S (2 ^ (2 ^ (3 * i + 4)))) ≤ (2 : ℝ) ^ (6 * i + 8) * Real.exp (2 * C2) := by
    calc Real.exp (2 * S (2 ^ (2 ^ (3 * i + 4))))
        ≤ Real.exp (2 * Real.log ((2 ^ (3 * i + 4) : ℕ) : ℝ) + 2 * C2) := by
          apply Real.exp_le_exp.mpr; linarith
      _ = ((2 ^ (3 * i + 4) : ℕ) : ℝ) ^ 2 * Real.exp (2 * C2) := by
          rw [Real.exp_add, exp_two_mul_log _ ha0]
      _ = (2 : ℝ) ^ (6 * i + 8) * Real.exp (2 * C2) := by
          rw [pow_two_cast, ← pow_mul]; congr 2; ring
  have hgrow : (2 : ℝ) ^ (6 * i + 8) * 2 ^ i ≤ (2 : ℝ) ^ (2 ^ (i - 4)) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have := lin_le_two_pow' i hi
    omega
  have hp : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (i - 4)) := by positivity
  have hpi : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  calc ((2 : ℝ) ^ (2 ^ (i - 4)))⁻¹ * Real.exp (2 * S (2 ^ (2 ^ (3 * i + 4))))
      ≤ ((2 : ℝ) ^ (2 ^ (i - 4)))⁻¹ * ((2 : ℝ) ^ (6 * i + 8) * Real.exp (2 * C2)) := by gcongr
    _ ≤ Real.exp (2 * C2) / 2 ^ i := by
        rw [inv_mul_le_iff₀ hp, mul_div_assoc', le_div_iff₀ hpi]
        have := Real.exp_pos (2 * C2)
        nlinarith

lemma alpha2_le (i : ℕ) (hi : 12 ≤ i) :
    (1 / ((2 ^ (2 ^ (3 * i + 4)) : ℕ) : ℝ)) * Real.exp (34 + S (2 ^ (2 ^ (4 * i + 4)))) ≤
      Real.exp (34 + C2) / 2 ^ i := by
  have hS := S_pow_le (2 ^ (4 * i + 4)) Nat.one_le_two_pow
  have hb0 : (0 : ℝ) < ((2 ^ (4 * i + 4) : ℕ) : ℝ) := by positivity
  have hE : Real.exp (34 + S (2 ^ (2 ^ (4 * i + 4)))) ≤ (2 : ℝ) ^ (4 * i + 4) * Real.exp (34 + C2) := by
    calc Real.exp (34 + S (2 ^ (2 ^ (4 * i + 4))))
        ≤ Real.exp (Real.log ((2 ^ (4 * i + 4) : ℕ) : ℝ) + (34 + C2)) := by
          apply Real.exp_le_exp.mpr; linarith
      _ = (2 : ℝ) ^ (4 * i + 4) * Real.exp (34 + C2) := by
          rw [Real.exp_add, Real.exp_log hb0, pow_two_cast]
  have hgrow : (2 : ℝ) ^ (4 * i + 4) * 2 ^ i ≤ (2 : ℝ) ^ (2 ^ (3 * i + 4)) := by
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have := lin_le_two_pow (3 * i + 4) (by omega)
    omega
  have hp : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (3 * i + 4)) := by positivity
  have hpi : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [pow_two_cast]
  calc 1 / (2 : ℝ) ^ (2 ^ (3 * i + 4)) * Real.exp (34 + S (2 ^ (2 ^ (4 * i + 4))))
      ≤ 1 / (2 : ℝ) ^ (2 ^ (3 * i + 4)) * ((2 : ℝ) ^ (4 * i + 4) * Real.exp (34 + C2)) := by gcongr
    _ ≤ Real.exp (34 + C2) / 2 ^ i := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hp hpi]
        have := Real.exp_pos (34 + C2)
        nlinarith

/-- `S(2^b) - S(2^a) ≤ i + C3` for the chosen scales. -/
lemma S_diff_le (i : ℕ) :
    S (2 ^ (2 ^ (4 * i + 4))) - S (2 ^ (2 ^ (3 * i + 4))) ≤ i + C3 := by
  have h1 := S_pow_le (2 ^ (4 * i + 4)) Nat.one_le_two_pow
  have h2 := S_pow_ge (2 ^ (3 * i + 4)) Nat.one_le_two_pow
  have e : Real.log ((2 ^ (4 * i + 4) : ℕ) : ℝ) - Real.log ((2 ^ (3 * i + 4) : ℕ) : ℝ) = i * Real.log 2 := by
    rw [pow_two_cast, pow_two_cast, Real.log_pow, Real.log_pow]; push_cast; ring
  have hl : (i : ℝ) * Real.log 2 ≤ i := by
    have : (0 : ℝ) ≤ i := by positivity
    nlinarith [log_two_lt_one]
  unfold C3
  linarith

lemma S_diff_nonneg (i : ℕ) : 0 ≤ S (2 ^ (2 ^ (4 * i + 4))) - S (2 ^ (2 ^ (3 * i + 4))) := by
  rw [← sum_Ioc_primes_eq _ _ (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  exact sum_nonneg (fun _ _ ↦ by positivity)

end Erdos456D


-- ===== D5.5d: the γ bound and the scale step

namespace Erdos456D

open Finset Erdos456Mertens

lemma gamma_alg (w E X Y Zp P i E1 E2 C3 : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hP : 1 ≤ P)
    (hi : 0 ≤ i) (hC3 : 1 ≤ C3) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hE0 : 0 ≤ E)
    (hE : E ≤ E1 * (4 * P ^ 2)) (hX0 : 0 ≤ X) (hX : X ≤ E2 * (4 * i) / (16 * P ^ 3))
    (hY0 : 0 ≤ Y) (hY : Y ≤ (i + C3) / P ^ 4) (hZ0 : 0 ≤ Zp) (hZ : Zp ≤ 2 * (i + C3) / P) :
    w * (E * (X + Y) + Zp) ≤ (E1 * E2 + 4 * E1 * C3 + 2 * C3) * (i + 1) / P := by
  have hP0 : 0 < P := by linarith
  have h1 : E * (X + Y) ≤ E1 * (4 * P ^ 2) * (E2 * (4 * i) / (16 * P ^ 3) + (i + C3) / P ^ 4) :=
    mul_le_mul hE (_root_.add_le_add hX hY) (by positivity) (by positivity)
  have h2 : E1 * (4 * P ^ 2) * (E2 * (4 * i) / (16 * P ^ 3) + (i + C3) / P ^ 4) =
      E1 * E2 * i / P + 4 * E1 * (i + C3) / P ^ 2 := by
    field_simp; ring
  have h3 : 4 * E1 * (i + C3) / P ^ 2 ≤ 4 * E1 * (i + C3) / P :=
    div_le_div_of_nonneg_left (by positivity) hP0 (by nlinarith)
  have hT : E * (X + Y) + Zp ≤ (E1 * E2 * i + 4 * E1 * (i + C3) + 2 * (i + C3)) / P := by
    have e : (E1 * E2 * i + 4 * E1 * (i + C3) + 2 * (i + C3)) / P =
        E1 * E2 * i / P + 4 * E1 * (i + C3) / P + 2 * (i + C3) / P := by ring
    linarith
  have hnum : E1 * E2 * i + 4 * E1 * (i + C3) + 2 * (i + C3) ≤
      (E1 * E2 + 4 * E1 * C3 + 2 * C3) * (i + 1) := by
    have hiC : i + C3 ≤ C3 * (i + 1) := by nlinarith
    nlinarith [mul_nonneg hE1 hE2, mul_le_mul_of_nonneg_left hiC hE1]
  have hT2 : E * (X + Y) + Zp ≤ (E1 * E2 + 4 * E1 * C3 + 2 * C3) * (i + 1) / P :=
    hT.trans (div_le_div_of_nonneg_right hnum hP0.le)
  have hT0 : 0 ≤ E * (X + Y) + Zp := by positivity
  nlinarith

lemma gamma_le (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) (i : ℕ) (hi : 12 ≤ i) :
    w * (Real.exp (34 + w * S (2 ^ (2 ^ (4 * i + 4)))) *
          (10000 * Erdos456Avg.U 6 ^ 2 * Real.exp (34 + S (2 ^ (4 * i))) /
              ((2 ^ (3 * i + 4) : ℕ) : ℝ) +
            (S (2 ^ (2 ^ (4 * i + 4))) - S (2 ^ (2 ^ (3 * i + 4)))) / ((2 ^ (4 * i) : ℕ) : ℝ)) +
        (2 / Real.sqrt ((2 ^ (2 ^ (3 * i + 4)) : ℕ) : ℝ)) *
          (S (2 ^ (2 ^ (4 * i + 4))) - S (2 ^ (2 ^ (3 * i + 4))))) ≤
      (E1 * E2 + 4 * E1 * C3 + 2 * C3) * (i + 1) / 2 ^ i := by
  set P : ℝ := (2 : ℝ) ^ i with hPdef
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP0 : 0 < P := by linarith
  have hSd := S_diff_le i
  have hSd0 := S_diff_nonneg i
  have hC3 := C3_ge
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have hE2 : 0 ≤ E2 := by unfold E2; positivity
  have hiR : (0 : ℝ) ≤ i := by positivity
  apply gamma_alg w _ _ _ _ P i E1 E2 C3 hw0.le (by linarith) hP hiR hC3 hE1 hE2
    (Real.exp_pos _).le
  · -- E
    have hS := S_pow_le (2 ^ (4 * i + 4)) Nat.one_le_two_pow
    have hS0 := S_nonneg (2 ^ (2 ^ (4 * i + 4)))
    have hlog : Real.log ((2 ^ (4 * i + 4) : ℕ) : ℝ) = 2 * Real.log (4 * P ^ 2) := by
      rw [pow_two_cast, hPdef, Real.log_pow, show (4 : ℝ) * (2 ^ i) ^ 2 = 2 ^ (2 * i + 2) by ring,
        Real.log_pow]
      push_cast; ring
    have hwS : w * S (2 ^ (2 ^ (4 * i + 4))) ≤ C2 / 2 + Real.log (4 * P ^ 2) := by
      nlinarith
    calc Real.exp (34 + w * S (2 ^ (2 ^ (4 * i + 4)))) ≤ Real.exp (34 + C2 / 2 + Real.log (4 * P ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = E1 * (4 * P ^ 2) := by rw [Real.exp_add, Real.exp_log (by positivity), E1]
  · positivity
  · -- X
    have hS := S_pow_le (4 * i) (by omega)
    have h4i : (0 : ℝ) < ((4 * i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * i)
    have hexp : Real.exp (34 + S (2 ^ (4 * i))) ≤ Real.exp (34 + C2) * (4 * i) := by
      calc Real.exp (34 + S (2 ^ (4 * i))) ≤ Real.exp (Real.log ((4 * i : ℕ) : ℝ) + (34 + C2)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (34 + C2) * (4 * i) := by
            rw [Real.exp_add, Real.exp_log h4i]; push_cast; ring
    have ha : ((2 ^ (3 * i + 4) : ℕ) : ℝ) = 16 * P ^ 3 := by
      rw [pow_two_cast, hPdef]; ring
    rw [ha]
    have : 10000 * Erdos456Avg.U 6 ^ 2 * Real.exp (34 + S (2 ^ (4 * i))) ≤ E2 * (4 * i) := by
      unfold E2
      have := Erdos456Avg.U_nonneg 6
      calc 10000 * Erdos456Avg.U 6 ^ 2 * Real.exp (34 + S (2 ^ (4 * i)))
          ≤ 10000 * Erdos456Avg.U 6 ^ 2 * (Real.exp (34 + C2) * (4 * i)) := by gcongr
        _ = _ := by ring
    exact div_le_div_of_nonneg_right this (by positivity)
  · positivity
  · -- Y
    have hV : ((2 ^ (4 * i) : ℕ) : ℝ) = P ^ 4 := by rw [pow_two_cast, hPdef]; ring
    rw [hV]
    exact div_le_div_of_nonneg_right hSd (by positivity)
  · positivity
  · -- Z'
    have hsq : P ≤ Real.sqrt ((2 ^ (2 ^ (3 * i + 4)) : ℕ) : ℝ) := by
      rw [Real.le_sqrt hP0.le (by positivity), pow_two_cast, hPdef, ← pow_mul]
      apply pow_le_pow_right₀ (by norm_num)
      have := lin_le_two_pow (3 * i + 4) (by omega)
      omega
    calc 2 / Real.sqrt ((2 ^ (2 ^ (3 * i + 4)) : ℕ) : ℝ) *
          (S (2 ^ (2 ^ (4 * i + 4))) - S (2 ^ (2 ^ (3 * i + 4))))
        ≤ 2 / P * (i + C3) := by
          apply mul_le_mul _ hSd hSd0 (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) hP0 hsq
      _ = 2 * (i + C3) / P := by ring

/-- **Scale step.** For `i ≥ 12`, with `N_i = 2^(2^(4i+4))`:
`Z(N_i) ≤ Z(N_{i-1}) + Kc (i+1)/2^i + Z(N_i) · Kc (i+1)/2^i`. -/
theorem scale_step (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) (i : ℕ) (hi : 12 ≤ i) :
    Z w (2 ^ (2 ^ (4 * i + 4))) ≤ Z w (2 ^ (2 ^ (4 * i))) + Kc * (i + 1) / 2 ^ i +
      Z w (2 ^ (2 ^ (4 * i + 4))) * (Kc * (i + 1) / 2 ^ i) := by
  have hTN : 2 ^ (2 ^ (4 * i)) ≤ 2 ^ (2 ^ (4 * i + 4)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have ha : 144 ≤ 2 ^ (3 * i + 4) := by
    calc 144 ≤ 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (3 * i + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hab : 2 ^ (3 * i + 4) ≤ 2 ^ (4 * i + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsc := scale_ineq w hw0 hw (2 ^ (4 * i)) (2 ^ (3 * i + 4)) (2 ^ (4 * i + 4)) (2 ^ (4 * i))
    ha hab Nat.one_le_two_pow
  have hα1 := alpha1_le i hi
  have hα2 := alpha2_le i hi
  have hγ := gamma_le w hw0 hw i hi
  have hZ0 : 0 ≤ Z w (2 ^ (2 ^ (4 * i + 4))) := sum_nonneg (fun d _ ↦ fw_nonneg hw0.le d)
  have hsplit := Z_split w hTN
  have hP0 : (0 : ℝ) < 2 ^ i := by positivity
  have hiR : (0 : ℝ) ≤ i := by positivity
  have hC3 := C3_ge
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have hE2 : 0 ≤ E2 := by unfold E2; positivity
  have hα : Real.exp (2 * C2) / 2 ^ i + Real.exp (34 + C2) / 2 ^ i ≤ Kc * (i + 1) / 2 ^ i := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hP0.le
    unfold Kc
    have h1 := Real.exp_pos (2 * C2)
    have h2 := Real.exp_pos (34 + C2)
    nlinarith [mul_nonneg hE1 hE2, mul_nonneg hE1 (by linarith : (0 : ℝ) ≤ C3)]
  have hγ' : (E1 * E2 + 4 * E1 * C3 + 2 * C3) * (i + 1) / 2 ^ i ≤ Kc * (i + 1) / 2 ^ i := by
    apply div_le_div_of_nonneg_right _ hP0.le
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    unfold Kc
    have h1 := Real.exp_pos (2 * C2)
    have h2 := Real.exp_pos (34 + C2)
    linarith
  have hprod := mul_le_mul_of_nonneg_left (hγ.trans hγ') hZ0
  linarith

end Erdos456D


-- ===== D5.5e: Grönwall — the weighted sum is bounded

namespace Erdos456D

open Finset Filter Topology Erdos456Mertens

lemma sum_lin_geom_le (n : ℕ) : ∑ k ∈ range n, ((k : ℝ) + 1) / 2 ^ k ≤ 4 - (2 * n + 4) / 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ]
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have e : (4 : ℝ) - (2 * ((n + 1 : ℕ) : ℝ) + 4) / 2 ^ (n + 1) =
        4 - (2 * n + 4) / 2 ^ n + ((n : ℝ) + 1) / 2 ^ n := by
      push_cast; rw [pow_succ]; field_simp; ring
    rw [e]; linarith

lemma sum_Ioc_lin_geom_le (a n : ℕ) : ∑ k ∈ Ioc a (a + n), ((k : ℝ) + 1) / 2 ^ k ≤ 4 := by
  calc ∑ k ∈ Ioc a (a + n), ((k : ℝ) + 1) / 2 ^ k ≤ ∑ k ∈ range (a + n + 1), ((k : ℝ) + 1) / 2 ^ k := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk; simp only [mem_Ioc, mem_range] at hk ⊢; omega
        · intro _ _ _; positivity
    _ ≤ 4 - (2 * ((a + n + 1 : ℕ) : ℝ) + 4) / 2 ^ (a + n + 1) := sum_lin_geom_le _
    _ ≤ 4 := by have : (0 : ℝ) ≤ (2 * ((a + n + 1 : ℕ) : ℝ) + 4) / 2 ^ (a + n + 1) := by positivity
                linarith

lemma eventually_eps_small (K : ℝ) : ∃ i1 : ℕ, ∀ i : ℕ, i1 ≤ i → K * ((i : ℝ) + 1) / 2 ^ i ≤ 1 / 2 := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (r := (2 : ℝ)) (by norm_num)
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (r := (2 : ℝ)) (by norm_num)
  have ht : Tendsto (fun i : ℕ ↦ K * ((i : ℝ) + 1) / 2 ^ i) atTop (𝓝 0) := by
    have := (h1.add h0).const_mul K
    simp only [pow_one, pow_zero, add_zero, mul_zero] at this
    refine this.congr (fun i ↦ ?_)
    field_simp
  have hev := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨i1, hi1⟩ := eventually_atTop.mp hev
  exact ⟨i1, fun i hi ↦ (hi1 i hi).le⟩

lemma Kc_nonneg : 0 ≤ Kc := by
  unfold Kc
  have hC3 := C3_ge
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have hE2 : 0 ≤ E2 := by unfold E2; positivity
  have := Real.exp_pos (2 * C2)
  have := Real.exp_pos (34 + C2)
  nlinarith [mul_nonneg hE1 hE2]

/-- **D: the weighted sum `Σ_{d ≥ 1} w^Ω(d)/m(d)` converges** (partial sums are bounded),
for every `0 < w ≤ 1/2`. -/
theorem weighted_sum_bounded (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    ∃ B, ∀ N, ∑ d ∈ Icc 1 N, w ^ ArithmeticFunction.cardFactors d / (Erdos456.m d : ℝ) ≤ B := by
  obtain ⟨i0, hi0⟩ := eventually_eps_small Kc
  set i1 := max i0 12 with hi1
  let ε : ℕ → ℝ := fun i ↦ Kc * ((i : ℝ) + 1) / 2 ^ i
  let Zi : ℕ → ℝ := fun i ↦ Z w (2 ^ (2 ^ (4 * i + 4)))
  have hε0 : ∀ i, 0 ≤ ε i := fun i ↦ by have := Kc_nonneg; positivity
  have hstep : ∀ i : ℕ, i1 ≤ i → Zi i ≤ (Zi (i - 1) + ε i) * Real.exp (2 * ε i) := by
    intro i hi
    have h12 : 12 ≤ i := le_trans (le_max_right _ _) hi
    have hsmall : ε i ≤ 1 / 2 := hi0 i (le_trans (le_max_left _ _) hi)
    have hs := scale_step w hw0 hw i h12
    have hidx : 4 * i = 4 * (i - 1) + 4 := by omega
    have hprev : Z w (2 ^ (2 ^ (4 * i))) = Zi (i - 1) := by simp only [Zi]; rw [hidx]
    rw [hprev] at hs
    have hZ0 : 0 ≤ Zi i := sum_nonneg (fun d _ ↦ fw_nonneg hw0.le d)
    have hZp0 : 0 ≤ Zi (i - 1) := sum_nonneg (fun d _ ↦ fw_nonneg hw0.le d)
    have he0 := hε0 i
    -- `Z_i (1 - ε) ≤ Z_{i-1} + ε`, so `Z_i ≤ (Z_{i-1} + ε)(1 + 2ε)`
    have h1 : Zi i * (1 - ε i) ≤ Zi (i - 1) + ε i := by
      simp only [Zi, ε] at hs ⊢; nlinarith
    have h2 : Zi i ≤ (Zi (i - 1) + ε i) * (1 + 2 * ε i) := by
      have hden : 1 / 2 ≤ 1 - ε i := by linarith
      by_contra hcon
      push_neg at hcon
      have : (Zi (i - 1) + ε i) * (1 + 2 * ε i) * (1 - ε i) < Zi i * (1 - ε i) :=
        mul_lt_mul_of_pos_right hcon (by linarith)
      have key : Zi (i - 1) + ε i ≤ (Zi (i - 1) + ε i) * (1 + 2 * ε i) * (1 - ε i) := by
        nlinarith [mul_nonneg (add_nonneg hZp0 he0) (mul_nonneg he0 (by linarith : 0 ≤ 1 - 2 * ε i))]
      linarith
    calc Zi i ≤ (Zi (i - 1) + ε i) * (1 + 2 * ε i) := h2
      _ ≤ (Zi (i - 1) + ε i) * Real.exp (2 * ε i) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [Real.add_one_le_exp (2 * ε i)]
  -- induction from `i1`
  have hind : ∀ n, Zi (i1 + n) ≤ (Zi i1 + ∑ k ∈ Ioc i1 (i1 + n), ε k) *
      Real.exp (2 * ∑ k ∈ Ioc i1 (i1 + n), ε k) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hstep (i1 + n + 1) (by omega)
      rw [show i1 + n + 1 - 1 = i1 + n by omega] at hs
      rw [← add_assoc, sum_Ioc_succ_top (by omega)]
      set A := ∑ k ∈ Ioc i1 (i1 + n), ε k
      have hA0 : 0 ≤ A := sum_nonneg (fun k _ ↦ hε0 k)
      have he := hε0 (i1 + n + 1)
      calc Zi (i1 + n + 1) ≤ (Zi (i1 + n) + ε (i1 + n + 1)) * Real.exp (2 * ε (i1 + n + 1)) := hs
        _ ≤ ((Zi i1 + A) * Real.exp (2 * A) + ε (i1 + n + 1)) * Real.exp (2 * ε (i1 + n + 1)) := by
            gcongr
        _ ≤ ((Zi i1 + A + ε (i1 + n + 1)) * Real.exp (2 * A)) * Real.exp (2 * ε (i1 + n + 1)) := by
            gcongr
            have : 1 ≤ Real.exp (2 * A) := Real.one_le_exp (by linarith)
            nlinarith
        _ = (Zi i1 + (A + ε (i1 + n + 1))) * Real.exp (2 * (A + ε (i1 + n + 1))) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hsumε : ∀ n, ∑ k ∈ Ioc i1 (i1 + n), ε k ≤ 4 * Kc := by
    intro n
    have := sum_Ioc_lin_geom_le i1 n
    calc ∑ k ∈ Ioc i1 (i1 + n), ε k = Kc * ∑ k ∈ Ioc i1 (i1 + n), ((k : ℝ) + 1) / 2 ^ k := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; simp only [ε]; ring
      _ ≤ Kc * 4 := mul_le_mul_of_nonneg_left this Kc_nonneg
      _ = 4 * Kc := by ring
  have hZi1 : 0 ≤ Zi i1 := sum_nonneg (fun d _ ↦ fw_nonneg hw0.le d)
  refine ⟨(Zi i1 + 4 * Kc) * Real.exp (2 * (4 * Kc)), fun N ↦ ?_⟩
  have hNle : N ≤ 2 ^ (2 ^ (4 * (i1 + N) + 4)) := by
    calc N ≤ 2 ^ N := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (2 ^ (4 * (i1 + N) + 4)) := Nat.pow_le_pow_right (by norm_num)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hZN : Z w N ≤ Zi (i1 + N) := Z_mono hw0.le hNle
  have hA := hsumε N
  have hA0 : 0 ≤ ∑ k ∈ Ioc i1 (i1 + N), ε k := sum_nonneg (fun k _ ↦ hε0 k)
  calc ∑ d ∈ Icc 1 N, w ^ ArithmeticFunction.cardFactors d / (Erdos456.m d : ℝ) = Z w N := rfl
    _ ≤ Zi (i1 + N) := hZN
    _ ≤ _ := hind N
    _ ≤ (Zi i1 + 4 * Kc) * Real.exp (2 * (4 * Kc)) := by
        have := Kc_nonneg
        gcongr <;> linarith

end Erdos456D


-- ===== E1: Ω-Chernoff bounds

namespace Erdos456E

open Finset Erdos456Mertens ArithmeticFunction

/-- `Ω_t(s)`: prime factors of `s` up to `t`, with multiplicity. -/
def OmLE (t s : ℕ) : ℕ := ∑ p ∈ s.primeFactors.filter (· ≤ t), s.factorization p

lemma OmLE_mul {t d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hdt : ∀ p ∈ d.primeFactors, p ≤ t) :
    OmLE t (d * e) = cardFactors d + OmLE t e := by
  classical
  unfold OmLE
  rw [Nat.factorization_mul hd he, Nat.primeFactors_mul hd he, cardFactors_eq_sum_factorization,
    Finsupp.sum, Nat.support_factorization]
  simp only [Finsupp.add_apply]
  rw [sum_add_distrib]
  congr 1
  · symm
    apply sum_subset
    · intro p hp
      simp only [mem_filter, mem_union]
      exact ⟨Or.inl hp, hdt p hp⟩
    · intro p _ hp
      by_contra h
      apply hp
      exact Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h
  · symm
    apply sum_subset
    · intro p hp
      simp only [mem_filter, mem_union] at hp ⊢
      exact ⟨Or.inr hp.1, hp.2⟩
    · intro p hp hpn
      simp only [mem_filter, mem_union] at hp hpn
      by_contra h
      exact hpn ⟨Nat.support_factorization e ▸ Finsupp.mem_support_iff.mpr h, hp.2⟩

lemma sum_val_eq_OmLE {N t s : ℕ} (hs : s ∈ Icc 1 N) :
    ∑ p ∈ (primesLE N).filter (· ≤ t), padicValNat p s = OmLE t s := by
  classical
  unfold OmLE
  symm
  calc ∑ p ∈ s.primeFactors.filter (· ≤ t), s.factorization p
      = ∑ p ∈ s.primeFactors.filter (· ≤ t), padicValNat p s :=
        sum_congr rfl (fun p hp ↦ Nat.factorization_def s
          (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
    _ = _ := by
        apply sum_subset
        · intro p hp
          simp only [mem_filter] at hp ⊢
          exact ⟨primeFactors_sub_primesLE hs hp.1, hp.2⟩
        · intro p hp hpn
          simp only [mem_filter, mem_Icc] at hp hpn hs
          have hpp := (mem_primesLE.mp hp.1).2
          have : Fact p.Prime := ⟨hpp⟩
          apply padicValNat.eq_zero_of_not_dvd
          intro h
          exact hpn ⟨Nat.mem_primeFactors.mpr ⟨hpp, h, by omega⟩, hp.2⟩

lemma tilt_term_eq (z : ℝ) {N t s : ℕ} (hs : s ∈ Icc 1 N) :
    ∏ p ∈ primesLE N, ((if p ≤ t then z else 1) / (p : ℝ)) ^ padicValNat p s =
      z ^ OmLE t s / s := by
  classical
  simp_rw [div_pow]
  rw [prod_div_distrib]
  congr 1
  · rw [← sum_val_eq_OmLE hs, ← prod_pow_eq_pow_sum, prod_filter]
    apply prod_congr rfl
    intro p _
    split_ifs <;> simp
  · have h := prod_S_pow_padicValNat (primesLE N) subset_rfl hs (primeFactors_sub_primesLE hs)
    exact_mod_cast h

/-- Generic tilted Euler bound: `Σ_{s ≤ N} z^{Ω_t(s)}/s ≤ ∏_{p ≤ N} (1 + r_p/(1 - r_p))`. -/
lemma tilt_le (z : ℝ) (hz0 : 0 ≤ z) (hz2 : z < 2) (N t : ℕ) :
    ∑ s ∈ Icc 1 N, z ^ OmLE t s / (s : ℝ) ≤
      ∏ p ∈ primesLE N, (1 + 1 * ((if p ≤ t then z else 1) / (p : ℝ)) /
        (1 - (if p ≤ t then z else 1) / (p : ℝ))) := by
  classical
  have hr1 : ∀ p ∈ primesLE N, (if p ≤ t then z else 1) / (p : ℝ) < 1 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
    rw [div_lt_one (by linarith)]
    split_ifs <;> linarith
  have hE := weighted_euler_le N (primesLE N) subset_rfl (fun _ ↦ 1)
    (fun p ↦ (if p ≤ t then z else 1) / (p : ℝ)) (fun _ ↦ zero_le_one)
    (fun p ↦ by split_ifs <;> positivity) hr1
  have hfilt : (Icc 1 N).filter (fun d ↦ d.primeFactors ⊆ primesLE N) = Icc 1 N :=
    filter_true_of_mem (fun d hd ↦ primeFactors_sub_primesLE hd)
  rw [hfilt] at hE
  simp only [prod_const_one, one_mul] at hE
  simp only [one_mul]
  refine le_trans (le_of_eq ?_) hE
  exact sum_congr rfl (fun s hs ↦ (tilt_term_eq z hs).symm)

lemma local_up {x z : ℝ} (hx : 2 ≤ x) (hz1 : 0 ≤ z) (hz : z ≤ 3 / 2) :
    1 + z / x / (1 - z / x) ≤ Real.exp (z * (1 / x) + 9 * (1 / x ^ 2)) := by
  have hx0 : 0 < x := by linarith
  have hxz : 0 < x - z := by linarith
  have e : z / x / (1 - z / x) = z / (x - z) := by field_simp
  rw [e]
  have key : z / (x - z) ≤ z * (1 / x) + 9 * (1 / x ^ 2) := by
    rw [div_le_iff₀ hxz]
    have : z * (1 / x) + 9 * (1 / x ^ 2) = (z * x + 9) / x ^ 2 := by field_simp
    rw [this, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hz1 hx0.le, mul_nonneg (mul_nonneg hz1 hz1) hx0.le]
  linarith [Real.add_one_le_exp (z * (1 / x) + 9 * (1 / x ^ 2))]

/-- **Ω-Chernoff, upper tail.** For `0 ≤ z ≤ 3/2`:
`Σ_{s ≤ N} z^{Ω_t(s)}/s ≤ exp(9 + Σ_{p ≤ N} 1/p + (z-1) Σ_{p ≤ min(t,N)} 1/p)`. -/
theorem omega_chernoff (z : ℝ) (hz0 : 0 ≤ z) (hz : z ≤ 3 / 2) (N t : ℕ) :
    ∑ s ∈ Icc 1 N, z ^ OmLE t s / (s : ℝ) ≤
      Real.exp (9 + S N + (z - 1) * ∑ p ∈ (primesLE N).filter (· ≤ t), (1 : ℝ) / p) := by
  classical
  refine (tilt_le z hz0 (by linarith) N t).trans ?_
  calc ∏ p ∈ primesLE N, (1 + 1 * ((if p ≤ t then z else 1) / (p : ℝ)) /
          (1 - (if p ≤ t then z else 1) / (p : ℝ)))
      ≤ ∏ p ∈ primesLE N, Real.exp ((if p ≤ t then z else 1) * (1 / (p : ℝ)) + 9 * (1 / (p : ℝ) ^ 2)) := by
        apply prod_le_prod₀
        · intro p hp
          have : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
          have h1 : (if p ≤ t then z else 1) / (p : ℝ) < 1 := by
            rw [div_lt_one (by linarith)]; split_ifs <;> linarith
          have : 0 ≤ (if p ≤ t then z else 1) / (p : ℝ) := by split_ifs <;> positivity
          have : 0 ≤ 1 * ((if p ≤ t then z else 1) / (p : ℝ)) / (1 - (if p ≤ t then z else 1) / (p : ℝ)) := by
            apply div_nonneg (by linarith); linarith
          linarith
        · intro p hp
          have hx : (2 : ℝ) ≤ p := by exact_mod_cast (mem_primesLE.mp hp).2.two_le
          rw [one_mul]
          split_ifs
          · exact local_up hx hz0 hz
          · exact local_up hx zero_le_one (by norm_num)
    _ = Real.exp (∑ p ∈ primesLE N, ((if p ≤ t then z else 1) * (1 / (p : ℝ)) + 9 * (1 / (p : ℝ) ^ 2))) :=
        (Real.exp_sum _ _).symm
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [sum_add_distrib, ← mul_sum]
        have h9 := sum_primes_inv_sq_le N
        have hsplit : ∑ p ∈ primesLE N, (if p ≤ t then z else 1) * (1 / (p : ℝ)) =
            S N + (z - 1) * ∑ p ∈ (primesLE N).filter (· ≤ t), (1 : ℝ) / p := by
          rw [S, sum_filter, mul_sum, ← sum_add_distrib]
          apply sum_congr rfl
          intro p _
          split_ifs <;> ring
        rw [hsplit]
        linarith

end Erdos456E


-- ===== E2: Ω-regularity

namespace Erdos456E

open Finset Erdos456Mertens

theorem omega_chernoff_ge (N t : ℕ) (ht : 2 ≤ t) (hN : 2 ≤ N) {z : ℝ} (hz : 1 ≤ z) (hz32 : z ≤ 3 / 2) :
    ∑ s ∈ Icc 1 N, z ^ OmLE t s / (s : ℝ) ≤
      Real.exp (9 + C2) * Real.exp ((z - 1) * C2) * Real.log N * Real.log t ^ (z - 1) := by
  have h := omega_chernoff z (by linarith) hz32 N t
  have hsub : ∑ p ∈ (primesLE N).filter (· ≤ t), (1 : ℝ) / p ≤ S t := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_primesLE] at hp ⊢
      exact ⟨hp.2, hp.1.2⟩
    · intro _ _ _; positivity
  have hSt := S_le t ht
  have hlogt : 0 < Real.log t := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
  refine h.trans ?_
  have h1 : Real.exp (S N) ≤ Real.exp C2 * Real.log N := exp_S_le N hN
  have h2 : Real.exp ((z - 1) * ∑ p ∈ (primesLE N).filter (· ≤ t), (1 : ℝ) / p) ≤
      Real.exp ((z - 1) * C2) * Real.log t ^ (z - 1) := by
    rw [Real.rpow_def_of_pos hlogt, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : (z - 1) * ∑ p ∈ (primesLE N).filter (· ≤ t), (1 : ℝ) / p ≤
        (z - 1) * (Real.log (Real.log t) + C2) :=
      mul_le_mul_of_nonneg_left (by unfold C2; linarith) (by linarith)
    linarith
  calc Real.exp (9 + S N + (z - 1) * ∑ p ∈ (primesLE N).filter (· ≤ t), (1 : ℝ) / p)
      = Real.exp 9 * Real.exp (S N) * Real.exp ((z - 1) * ∑ p ∈ (primesLE N).filter (· ≤ t), (1 : ℝ) / p) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp 9 * (Real.exp C2 * Real.log N) * (Real.exp ((z - 1) * C2) * Real.log t ^ (z - 1)) := by
        gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- Ω-irregular: some level `t_j` (`1 ≤ j ≤ J`) has `Ω_{t_j}(s) > C j log 2 + K`. -/
def IrregOm (C K : ℝ) (J s : ℕ) : Prop :=
  ∃ j ∈ Icc 1 J, C * j * Real.log 2 + K < (OmLE (tj j) s : ℝ)

open scoped Classical in
/-- **R3 (Ω version).** The `1/s`-mass of irregular `s ≤ N` is at most `z^{-K}` times a constant times `log N`,
for any `z > 1` with `z - 1 < C log z` (possible exactly when `C > 1`). -/
theorem irregular_mass_Om (N J : ℕ) (hN : 2 ≤ N) (C K z : ℝ) (hz : 1 < z)
    (hzC : z - 1 < C * Real.log z) (hz32 : z ≤ 3 / 2) :
    ∑ s ∈ (Icc 1 N).filter (IrregOm C K J), (1 : ℝ) / s ≤
      Real.exp (9 + C2) * Real.exp ((z - 1) * C2) * Real.log 2 ^ (z - 1) *
        ((2 : ℝ) ^ (z - 1) / z ^ (C * Real.log 2) / (1 - (2 : ℝ) ^ (z - 1) / z ^ (C * Real.log 2))) *
        z ^ (-K) * Real.log N := by
  classical
  set r : ℝ := (2 : ℝ) ^ (z - 1) / z ^ (C * Real.log 2) with hr
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.rpow_def_of_pos hz0]
    apply Real.exp_lt_exp.mpr
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  set K0 : ℝ := Real.exp (9 + C2) * Real.exp ((z - 1) * C2) with hK0
  -- Pointwise: irregular `s` has `1 ≤ Σ_j z^{ω_j(s)} z^{-(C j log 2 + K)}`.
  have hpt : ∀ s ∈ (Icc 1 N).filter (IrregOm C K J), (1 : ℝ) / s ≤
      ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) * (z ^ OmLE (tj j) s / s) := by
    intro s hs
    obtain ⟨hsN, j, hj, hjgt⟩ := mem_filter.mp hs
    have hsR : (0 : ℝ) < s := by simp only [mem_Icc] at hsN; exact_mod_cast (by omega : 0 < s)
    have hterm : (1 : ℝ) / s ≤ z ^ (-(C * j * Real.log 2 + K)) * (z ^ OmLE (tj j) s / s) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hsR, ← Real.rpow_natCast,
        ← Real.rpow_add hz0]
      apply Real.one_le_rpow hz.le
      linarith
    calc (1 : ℝ) / s ≤ z ^ (-(C * j * Real.log 2 + K)) * (z ^ OmLE (tj j) s / s) := hterm
      _ ≤ _ := single_le_sum (f := fun j : ℕ ↦ z ^ (-(C * j * Real.log 2 + K)) *
            (z ^ OmLE (tj j) s / s)) (fun _ _ ↦ by positivity) hj
  calc ∑ s ∈ (Icc 1 N).filter (IrregOm C K J), (1 : ℝ) / s
      ≤ ∑ s ∈ (Icc 1 N).filter (IrregOm C K J),
          ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) * (z ^ OmLE (tj j) s / s) := sum_le_sum hpt
    _ ≤ ∑ s ∈ Icc 1 N,
          ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) * (z ^ OmLE (tj j) s / s) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ sum_nonneg (fun _ _ ↦ by positivity))
    _ = ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) * ∑ s ∈ Icc 1 N, z ^ OmLE (tj j) s / s := by
        rw [sum_comm]; apply sum_congr rfl; intro j _; rw [mul_sum]
    _ ≤ ∑ j ∈ Icc 1 J, z ^ (-(C * j * Real.log 2 + K)) *
          (K0 * Real.log N * Real.log (tj j) ^ (z - 1)) := by
        apply sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := omega_chernoff_ge N (tj j) (two_le_tj j) hN hz.le hz32
        rw [hK0]; exact this
    _ = ∑ j ∈ Icc 1 J, (K0 * Real.log 2 ^ (z - 1) * z ^ (-K) * Real.log N) * r ^ j := by
        apply sum_congr rfl
        intro j _
        rw [log_tj, Real.mul_rpow (by positivity) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le, hr,
          div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (z - 1)), ← Real.rpow_natCast (z ^ (C * Real.log 2)),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hz0.le, ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul (by norm_num), neg_add, Real.rpow_add hz0, Real.rpow_neg hz0.le,
          Real.rpow_neg hz0.le]
        field_simp
    _ ≤ (K0 * Real.log 2 ^ (z - 1) * z ^ (-K) * Real.log N) * (r / (1 - r)) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by
          have : 0 ≤ Real.log N := Real.log_nonneg (by
            exact_mod_cast (by omega : 1 ≤ N))
          positivity)
        -- `Σ_{1 ≤ j ≤ J} r^j ≤ r/(1-r)`
        have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := J + 1) hr0.le hr1
        have : Icc 1 J = Ico 1 (J + 1) := rfl
        rw [this]
        simpa using hg
    _ = _ := by ring

end Erdos456E


-- ===== E3: lower tilt, and D's per-block decay

namespace Erdos456E

open Finset Erdos456Mertens Erdos456D

/-- **Ω-Chernoff, lower tilt.** For `1 ≤ t ≤ N`, `2 ≤ N`:
`Σ_{e ≤ N} (1/2)^{Ω_t(e)}/e ≤ e^{10 + C₂} · log N · (log (t+1))^{-1/2}`. -/
theorem half_tilt (N t : ℕ) (ht : 1 ≤ t) (htN : t ≤ N) (hN : 2 ≤ N) :
    ∑ e ∈ Icc 1 N, (1 / 2 : ℝ) ^ OmLE t e / (e : ℝ) ≤
      Real.exp (10 + C2) * Real.log N * Real.log (t + 1 : ℕ) ^ (-(1 / 2 : ℝ)) := by
  have h := omega_chernoff (1 / 2) (by norm_num) (by norm_num) N t
  rw [filter_primesLE htN] at h
  have hSt := S_ge t ht
  have hlogt : 0 < Real.log (t + 1 : ℕ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t + 1))
  refine h.trans ?_
  have h1 : Real.exp (S N) ≤ Real.exp C2 * Real.log N := exp_S_le N hN
  have h2 : Real.exp ((1 / 2 - 1) * S t) ≤ Real.exp 1 * Real.log (t + 1 : ℕ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hlogt, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc Real.exp (9 + S N + (1 / 2 - 1) * S t)
      = Real.exp 9 * Real.exp (S N) * Real.exp ((1 / 2 - 1) * S t) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp 9 * (Real.exp C2 * Real.log N) *
          (Real.exp 1 * Real.log (t + 1 : ℕ) ^ (-(1 / 2 : ℝ))) := by gcongr
    _ = _ := by
        rw [show (10 : ℝ) + C2 = 9 + 1 + C2 by ring, Real.exp_add, Real.exp_add]; ring

/-- **Per-block decay from D.** There is `B ≥ 0` with, for all `i ≥ 12`,
`Σ_{N_{i-1} < d ≤ N_i} (1/2)^Ω(d)/m(d) ≤ (1 + B) Kc (i+1)/2^i`. -/
theorem block_mass : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : ℕ, 12 ≤ i →
    ∑ d ∈ (Icc 1 (2 ^ (2 ^ (4 * i + 4)))).filter (fun d ↦ 2 ^ (2 ^ (4 * i)) < d), fw (1 / 2) d ≤
      (1 + B) * (Kc * (i + 1) / 2 ^ i) := by
  obtain ⟨B, hB⟩ := weighted_sum_bounded (1 / 2) (by norm_num) le_rfl
  have hB0 : 0 ≤ B := le_trans (by
    have : (0 : ℝ) ≤ ∑ d ∈ Icc 1 0, (1 / 2 : ℝ) ^ ArithmeticFunction.cardFactors d / (Erdos456.m d : ℝ) := by
      simp
    exact this) (hB 0)
  refine ⟨B, hB0, fun i hi ↦ ?_⟩
  have hs := scale_step (1 / 2) (by norm_num) le_rfl i hi
  have hTN : 2 ^ (2 ^ (4 * i)) ≤ 2 ^ (2 ^ (4 * i + 4)) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hsplit := Z_split (1 / 2) hTN
  have hZB : Z (1 / 2) (2 ^ (2 ^ (4 * i + 4))) ≤ B := hB _
  have hε : 0 ≤ Kc * (i + 1) / 2 ^ i := by have := Kc_nonneg; positivity
  have := mul_le_mul_of_nonneg_right hZB hε
  nlinarith

end Erdos456E


-- ===== E4a: Φ, the pointwise tilt, and the divisor swap

namespace Erdos456E

open Finset Erdos456Mertens Erdos456D Erdos456 Erdos456StepC

/-- `Φ(s) = Σ_{d ∣ s, d > 1} d/m(d)`. -/
noncomputable def Phi (s : ℕ) : ℝ := ∑ d ∈ s.divisors.filter (1 < ·), (d : ℝ) / m d

lemma Phi_nonneg (s : ℕ) : 0 ≤ Phi s := sum_nonneg (fun _ _ ↦ by positivity)

/-- Pointwise tilt: if `d ≤ N_i` and `de` is Ω-regular at level `4i+4 ≤ J`, then
`(d/m(d)) / (de) ≤ 2^{C(4i+4) log 2 + K} f_{1/2}(d) (1/2)^{Ω_{N_i}(e)}/e`. -/
lemma reg_term (C K : ℝ) (J i d e : ℕ) (hiJ : 4 * i + 4 ≤ J) (hd : 1 ≤ d)
    (hdN : d ≤ 2 ^ (2 ^ (4 * i + 4))) (he : 1 ≤ e) (hreg : ¬ IrregOm C K J (d * e)) :
    (d : ℝ) / m d * (1 / ((d * e : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (C * ((4 * i + 4 : ℕ) : ℝ) * Real.log 2 + K) * fw (1 / 2) d *
        ((1 / 2 : ℝ) ^ OmLE (2 ^ (2 ^ (4 * i + 4))) e / (e : ℝ)) := by
  have hle : (OmLE (tj (4 * i + 4)) (d * e) : ℝ) ≤ C * ((4 * i + 4 : ℕ) : ℝ) * Real.log 2 + K := by
    by_contra h
    push_neg at h
    exact hreg ⟨4 * i + 4, mem_Icc.mpr ⟨by omega, hiJ⟩, h⟩
  have hadd : OmLE (tj (4 * i + 4)) (d * e) =
      ArithmeticFunction.cardFactors d + OmLE (2 ^ (2 ^ (4 * i + 4))) e := by
    unfold tj
    apply OmLE_mul (by omega) (by omega)
    intro p hp
    exact (Nat.le_of_mem_primeFactors hp).trans hdN
  rw [hadd] at hle
  set L := C * ((4 * i + 4 : ℕ) : ℝ) * Real.log 2 + K
  set a := ArithmeticFunction.cardFactors d
  set b := OmLE (2 ^ (2 ^ (4 * i + 4))) e
  have hmd : (0 : ℝ) < m d := by exact_mod_cast (m_mem d (by omega)).1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have hkey : 1 ≤ (2 : ℝ) ^ L * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) := by
    rw [← pow_add]
    have e2 : ((1 / 2 : ℝ)) ^ (a + b) = (2 : ℝ) ^ (-((a + b : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [e2, ← Real.rpow_add (by norm_num)]
    apply Real.one_le_rpow (by norm_num)
    push_cast at hle ⊢
    linarith
  unfold fw
  push_cast
  calc (d : ℝ) / m d * (1 / (d * e)) = 1 / (m d * e) := by field_simp
    _ ≤ (2 : ℝ) ^ L * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b) / (m d * e) := by
        rw [div_le_div_iff_of_pos_right (by positivity)]; exact hkey
    _ = _ := by ring

/-- Generic splitting of `Σ_{d ≤ N}` at `T`. -/
lemma sum_split (g : ℕ → ℝ) {T N : ℕ} (hTN : T ≤ N) :
    ∑ d ∈ Icc 1 N, g d = ∑ d ∈ Icc 1 T, g d + ∑ d ∈ (Icc 1 N).filter (fun d ↦ T < d), g d := by
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) (fun d ↦ T < d), add_comm]
  congr 1
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext d
  simp only [mem_filter, mem_Icc, not_lt]
  omega

/-- Decomposition into an initial segment and the dyadic-tower blocks. -/
lemma sum_blocks (g : ℕ → ℝ) (i0 I : ℕ) (hI : i0 ≤ I) :
    ∑ d ∈ Icc 1 (2 ^ (2 ^ (4 * I + 4))), g d = ∑ d ∈ Icc 1 (2 ^ (2 ^ (4 * i0))), g d +
      ∑ i ∈ Icc i0 I, ∑ d ∈ (Icc 1 (2 ^ (2 ^ (4 * i + 4)))).filter
        (fun d ↦ 2 ^ (2 ^ (4 * i)) < d), g d := by
  induction I, hI using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton]
    exact sum_split g (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  | succ I hI ih =>
    rw [sum_Icc_succ_top (by omega), ← add_assoc, ← ih]
    have h := sum_split g (T := 2 ^ (2 ^ (4 * I + 4))) (N := 2 ^ (2 ^ (4 * (I + 1) + 4)))
      (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [h, show 4 * (I + 1) = 4 * I + 4 by ring]

/-- **Divisor swap.** `Σ_{s ∈ R} Φ(s)/s ≤ Σ_{d ≤ Y} (d/m(d)) Σ_{e ≤ Y, de ∈ R} 1/(de)`. -/
lemma Phi_swap (R : Finset ℕ) (Y : ℕ) (hR : R ⊆ Icc 1 Y) :
    ∑ s ∈ R, Phi s * (1 / (s : ℝ)) ≤
      ∑ d ∈ Icc 1 Y, (d : ℝ) / m d *
        ∑ e ∈ (Icc 1 Y).filter (fun e ↦ d * e ∈ R), (1 / ((d * e : ℕ) : ℝ)) := by
  classical
  unfold Phi
  simp_rw [sum_mul]
  calc ∑ s ∈ R, ∑ d ∈ s.divisors.filter (1 < ·), (d : ℝ) / m d * (1 / (s : ℝ))
      ≤ ∑ s ∈ R, ∑ d ∈ Icc 1 Y, if d ∣ s then (d : ℝ) / m d * (1 / (s : ℝ)) else 0 := by
        apply sum_le_sum
        intro s hs
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd
          have hsY := hR hs
          simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd hsY ⊢
          exact ⟨⟨by omega, (Nat.le_of_dvd (by omega) hd.1.1).trans hsY.2⟩, hd.1.1⟩
        · intro _ _ _; positivity
    _ = ∑ d ∈ Icc 1 Y, ∑ s ∈ R, if d ∣ s then (d : ℝ) / m d * (1 / (s : ℝ)) else 0 := sum_comm
    _ ≤ _ := by
        apply sum_le_sum
        intro d hd
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        rw [← sum_filter, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hinj : Set.InjOn (fun e ↦ d * e) ↑((Icc 1 Y).filter (fun e ↦ d * e ∈ R)) := by
          intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left (by omega) hab
        have himg : ∑ e ∈ (Icc 1 Y).filter (fun e ↦ d * e ∈ R), (1 / ((d * e : ℕ) : ℝ)) =
            ∑ s ∈ ((Icc 1 Y).filter (fun e ↦ d * e ∈ R)).image (fun e ↦ d * e), (1 / (s : ℝ)) :=
          (sum_image (f := fun s : ℕ ↦ (1 / (s : ℝ))) hinj).symm
        rw [himg]
        apply sum_le_sum_of_subset_of_nonneg
        · intro s hs
          obtain ⟨hsR, k, rfl⟩ := mem_filter.mp hs
          have hsY := hR hsR
          simp only [mem_Icc] at hsY
          refine mem_image.mpr ⟨k, ?_, rfl⟩
          simp only [mem_filter, mem_Icc]
          have hk : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with h | h
            · rw [h, mul_zero] at hsY; omega
            · exact h
          exact ⟨⟨hk, (Nat.le_mul_of_pos_left k (by omega)).trans hsY.2⟩, hsR⟩
        · intro _ _ _; positivity

end Erdos456E


-- ===== E4b: the regular Φ-sum is O(log Y)

namespace Erdos456E

open Finset Erdos456Mertens Erdos456D Erdos456 Erdos456StepC

lemma block_factor (C K : ℝ) (i Ni : ℕ) (hNi : Ni = 2 ^ (2 ^ (4 * i + 4))) :
    (2 : ℝ) ^ (C * ((4 * i + 4 : ℕ) : ℝ) * Real.log 2 + K) *
        Real.log ((Ni + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 ^ i) ≤
      (2 : ℝ) ^ (K + 1) * Real.log 2 ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (C * Real.log 2 - 3 / 4)) ^ (4 * i + 4) := by
  subst hNi
  set j := 4 * i + 4 with hj
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log ((2 ^ (2 ^ j) : ℕ) : ℝ) = (2 : ℝ) ^ j * Real.log 2 := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  have hpos : 0 < Real.log ((2 ^ (2 ^ j) : ℕ) : ℝ) := by rw [hlogN]; positivity
  have hmono : Real.log ((2 ^ (2 ^ j) + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      Real.log ((2 ^ (2 ^ j) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos hpos _ (by norm_num)
    apply Real.log_le_log (by positivity)
    push_cast; linarith
  have h2pos : (0 : ℝ) < 2 := by norm_num
  calc (2 : ℝ) ^ (C * ((j : ℕ) : ℝ) * Real.log 2 + K) *
        Real.log ((2 ^ (2 ^ j) + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 ^ i)
      ≤ (2 : ℝ) ^ (C * ((j : ℕ) : ℝ) * Real.log 2 + K) *
        Real.log ((2 ^ (2 ^ j) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 ^ i) := by gcongr
    _ = Real.log 2 ^ (-(1 / 2 : ℝ)) *
          (2 : ℝ) ^ ((C * ((j : ℕ) : ℝ) * Real.log 2 + K) + (j : ℝ) * (-(1 / 2 : ℝ)) + (-(i : ℝ))) := by
        have e1 : ((2 : ℝ) ^ j * Real.log 2) ^ (-(1 / 2 : ℝ)) =
            (2 : ℝ) ^ ((j : ℝ) * (-(1 / 2 : ℝ))) * Real.log 2 ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hl2.le, ← Real.rpow_natCast (2 : ℝ) j,
            ← Real.rpow_mul h2pos.le]
        have e2 : (1 : ℝ) / 2 ^ i = (2 : ℝ) ^ (-(i : ℝ)) := by
          rw [Real.rpow_neg h2pos.le, Real.rpow_natCast, one_div]
        rw [hlogN, e1, e2]
        simp only [Real.rpow_add h2pos]
        ring
    _ = Real.log 2 ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((K + 1) + (C * Real.log 2 - 3 / 4) * (j : ℝ)) := by
        congr 2
        rw [hj]; push_cast; ring
    _ = _ := by
        rw [Real.rpow_add h2pos, Real.rpow_mul h2pos.le, Real.rpow_natCast]
        ring

lemma sum_lin_geom_r (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) * r ^ i ≤ r / (1 - r) ^ 2 + 1 / (1 - r) := by
  have hn : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h2 := hasSum_geometric_of_lt_one hr0 hr1
  have h3 := h1.add h2
  have hs : ∑ i ∈ range n, ((i : ℝ) + 1) * r ^ i = ∑ i ∈ range n, ((i : ℝ) * r ^ i + r ^ i) := by
    apply sum_congr rfl; intro i _; ring
  rw [hs, one_div]
  exact sum_le_hasSum _ (fun i _ ↦ by positivity) h3

/-- **E4: regular Φ-sum.** For `C log 2 < 3/4`, `K ≥ 0` and `12 ≤ i0 ≤ I`, with `Y = N_I`:
`Σ_{s ≤ Y, Ω-regular} Φ(s)/s ≤ T_{i0}(1 + log Y) + A_K log Y`. -/
theorem reg_Phi_bound (C K : ℝ) (hC : C * Real.log 2 < 3 / 4) (B : ℝ) (hB0 : 0 ≤ B)
    (hBm : ∀ i : ℕ, 12 ≤ i →
      ∑ d ∈ (Icc 1 (2 ^ (2 ^ (4 * i + 4)))).filter (fun d ↦ 2 ^ (2 ^ (4 * i)) < d), fw (1 / 2) d ≤
        (1 + B) * (Kc * (i + 1) / 2 ^ i))
    (i0 I : ℕ) (hi0 : 12 ≤ i0) (hI : i0 ≤ I) :
    ∑ s ∈ (Icc 1 (2 ^ (2 ^ (4 * I + 4)))).filter (fun s ↦ ¬ IrregOm C K (4 * I + 4) s),
        Phi s * (1 / (s : ℝ)) ≤
      ((2 ^ (2 ^ (4 * i0)) : ℕ) : ℝ) * (1 + Real.log ((2 ^ (2 ^ (4 * I + 4)) : ℕ) : ℝ)) +
        Real.exp (10 + C2) * (1 + B) * Kc * ((2 : ℝ) ^ (K + 1) * Real.log 2 ^ (-(1 / 2 : ℝ))) *
          ((2 : ℝ) ^ (C * Real.log 2 - 3 / 4) / (1 - (2 : ℝ) ^ (C * Real.log 2 - 3 / 4)) ^ 2 +
            1 / (1 - (2 : ℝ) ^ (C * Real.log 2 - 3 / 4))) *
          Real.log ((2 ^ (2 ^ (4 * I + 4)) : ℕ) : ℝ) := by
  classical
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ (2 ^ (4 * I + 4)) := ⟨_, rfl⟩
  rw [← hY]
  set R := (Icc 1 Y).filter (fun s ↦ ¬ IrregOm C K (4 * I + 4) s) with hRdef
  set r : ℝ := (2 : ℝ) ^ (C * Real.log 2 - 3 / 4) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hY2 : 2 ≤ Y := by
    rw [hY]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hlogY' : 0 < Real.log Y := hlogY
  set g : ℕ → ℝ := fun d ↦ (d : ℝ) / m d *
    ∑ e ∈ (Icc 1 Y).filter (fun e ↦ d * e ∈ R), (1 / ((d * e : ℕ) : ℝ)) with hg
  have hsw := Phi_swap R Y (filter_subset _ _)
  have hbl := sum_blocks g i0 I hI
  rw [← hY] at hbl
  refine hsw.trans ?_
  change ∑ d ∈ Icc 1 Y, g d ≤ _
  rw [hbl]
  apply _root_.add_le_add
  · -- initial segment
    have hH : ∑ e ∈ Icc 1 Y, (1 : ℝ) / e ≤ 1 + Real.log Y := by
      have := harmonic_le_one_add_log Y
      rw [harmonic_eq_sum_Icc] at this
      push_cast at this
      simpa [one_div] using this
    calc ∑ d ∈ Icc 1 (2 ^ (2 ^ (4 * i0))), g d ≤ ∑ _d ∈ Icc 1 (2 ^ (2 ^ (4 * i0))), (1 + Real.log Y) := by
          apply sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hmd : (1 : ℝ) ≤ m d := by exact_mod_cast one_le_m hd1
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
          calc g d ≤ (d : ℝ) / m d * ∑ e ∈ Icc 1 Y, (1 / ((d * e : ℕ) : ℝ)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
            _ = (1 / m d) * ∑ e ∈ Icc 1 Y, (1 : ℝ) / e := by
                rw [mul_sum, mul_sum]; apply sum_congr rfl; intro e _; push_cast; field_simp
            _ ≤ 1 * (1 + Real.log Y) := by
                apply mul_le_mul _ hH (sum_nonneg (fun _ _ ↦ by positivity)) zero_le_one
                rw [div_le_one (by linarith)]; exact hmd
            _ = 1 + Real.log Y := one_mul _
      _ = _ := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf
  · -- blocks
    have hblock : ∀ i ∈ Icc i0 I,
        ∑ d ∈ (Icc 1 (2 ^ (2 ^ (4 * i + 4)))).filter (fun d ↦ 2 ^ (2 ^ (4 * i)) < d), g d ≤
          Real.exp (10 + C2) * (1 + B) * Kc * ((2 : ℝ) ^ (K + 1) * Real.log 2 ^ (-(1 / 2 : ℝ))) *
            Real.log Y * (((i : ℝ) + 1) * r ^ i) := by
      intro i hi
      obtain ⟨hi1, hiI⟩ := mem_Icc.mp hi
      obtain ⟨Ni, hNi⟩ : ∃ Ni, Ni = 2 ^ (2 ^ (4 * i + 4)) := ⟨_, rfl⟩
      have hfac := block_factor C K i Ni hNi
      have hNiY : Ni ≤ Y := by
        rw [hNi, hY]; exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [← hNi]
      set L := C * ((4 * i + 4 : ℕ) : ℝ) * Real.log 2 + K
      set H := ∑ e ∈ Icc 1 Y, (1 / 2 : ℝ) ^ OmLE Ni e / (e : ℝ) with hHdef
      have hHle : H ≤ Real.exp (10 + C2) * Real.log Y * Real.log (Ni + 1 : ℕ) ^ (-(1 / 2 : ℝ)) :=
        half_tilt Y Ni (hNi ▸ Nat.one_le_two_pow) hNiY hY2
      have hpt : ∀ d ∈ (Icc 1 Ni).filter (fun d ↦ 2 ^ (2 ^ (4 * i)) < d),
          g d ≤ (2 : ℝ) ^ L * fw (1 / 2) d * H := by
        intro d hd
        obtain ⟨hdI, _⟩ := mem_filter.mp hd
        obtain ⟨hd1, hdN⟩ := mem_Icc.mp hdI
        simp only [hg]
        rw [mul_sum]
        calc ∑ e ∈ (Icc 1 Y).filter (fun e ↦ d * e ∈ R), (d : ℝ) / m d * (1 / ((d * e : ℕ) : ℝ))
            ≤ ∑ e ∈ (Icc 1 Y).filter (fun e ↦ d * e ∈ R),
                (2 : ℝ) ^ L * fw (1 / 2) d * ((1 / 2 : ℝ) ^ OmLE Ni e / (e : ℝ)) := by
              apply sum_le_sum
              intro e he
              obtain ⟨heI, hdeR⟩ := mem_filter.mp he
              have hreg := (mem_filter.mp hdeR).2
              have := reg_term C K (4 * I + 4) i d e (by omega) hd1 (hNi ▸ hdN) (mem_Icc.mp heI).1 hreg
              rw [← hNi] at this
              exact this
          _ ≤ ∑ e ∈ Icc 1 Y, (2 : ℝ) ^ L * fw (1 / 2) d * ((1 / 2 : ℝ) ^ OmLE Ni e / (e : ℝ)) := by
              apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              intro e _ _
              have := fw_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) d
              positivity
          _ = _ := by rw [← mul_sum]
      have hfw := hBm i (by omega)
      rw [← hNi] at hfw
      have hH0 : 0 ≤ H := sum_nonneg (fun _ _ ↦ by positivity)
      have hKc := Kc_nonneg
      calc ∑ d ∈ (Icc 1 Ni).filter (fun d ↦ 2 ^ (2 ^ (4 * i)) < d), g d
          ≤ ∑ d ∈ (Icc 1 Ni).filter (fun d ↦ 2 ^ (2 ^ (4 * i)) < d), (2 : ℝ) ^ L * fw (1 / 2) d * H :=
            sum_le_sum hpt
        _ = (2 : ℝ) ^ L * H *
              ∑ d ∈ (Icc 1 Ni).filter (fun d ↦ 2 ^ (2 ^ (4 * i)) < d), fw (1 / 2) d := by
            rw [mul_sum]; apply sum_congr rfl; intro d _; ring
        _ ≤ (2 : ℝ) ^ L * (Real.exp (10 + C2) * Real.log Y * Real.log (Ni + 1 : ℕ) ^ (-(1 / 2 : ℝ))) *
              ((1 + B) * (Kc * (i + 1) / 2 ^ i)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hHle (by positivity)) hfw
              (sum_nonneg (fun d _ ↦ fw_nonneg (by norm_num) d)) (by positivity)
        _ = Real.exp (10 + C2) * (1 + B) * Kc * Real.log Y * ((i : ℝ) + 1) *
              ((2 : ℝ) ^ L * Real.log (Ni + 1 : ℕ) ^ (-(1 / 2 : ℝ)) * (1 / 2 ^ i)) := by ring
        _ ≤ Real.exp (10 + C2) * (1 + B) * Kc * Real.log Y * ((i : ℝ) + 1) *
              ((2 : ℝ) ^ (K + 1) * Real.log 2 ^ (-(1 / 2 : ℝ)) * r ^ (4 * i + 4)) := by
            exact mul_le_mul_of_nonneg_left hfac (by positivity)
        _ ≤ Real.exp (10 + C2) * (1 + B) * Kc * Real.log Y * ((i : ℝ) + 1) *
              ((2 : ℝ) ^ (K + 1) * Real.log 2 ^ (-(1 / 2 : ℝ)) * r ^ i) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1.le (by omega)) (by positivity)
        _ = _ := by ring
    refine (sum_le_sum hblock).trans ?_
    rw [← mul_sum]
    have hS : ∑ i ∈ Icc i0 I, ((i : ℝ) + 1) * r ^ i ≤ r / (1 - r) ^ 2 + 1 / (1 - r) := by
      calc ∑ i ∈ Icc i0 I, ((i : ℝ) + 1) * r ^ i ≤ ∑ i ∈ range (I + 1), ((i : ℝ) + 1) * r ^ i := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
            · intro _ _ _; positivity
        _ ≤ _ := sum_lin_geom_r r hr0.le hr1 _
    have hc : 0 ≤ Real.exp (10 + C2) * (1 + B) * Kc * ((2 : ℝ) ^ (K + 1) * Real.log 2 ^ (-(1 / 2 : ℝ))) *
        Real.log Y := by have := Kc_nonneg; positivity
    have := mul_le_mul_of_nonneg_left hS hc
    linarith

end Erdos456E


-- ===== E5: tightness of Φ

namespace Erdos456E

open Finset Erdos456Mertens Erdos456D

lemma consts_ok :
    (1.06 : ℝ) * Real.log 2 < 3 / 4 ∧ (1.05 : ℝ) - 1 < 1.06 * Real.log 1.05 := by
  constructor
  · have := Real.log_two_lt_d9; norm_num at this ⊢; nlinarith
  · have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.05 by norm_num)
    norm_num at h ⊢; nlinarith

/-- Choosing the tower level `I` for a given `Y`. -/
lemma choose_level (i0 Y : ℕ) (hY : 2 ≤ Y) : ∃ I, i0 ≤ I ∧ Y ≤ 2 ^ (2 ^ (4 * I + 4)) ∧
    Real.log ((2 ^ (2 ^ (4 * I + 4)) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (4 * i0 + 4) + 16) * Real.log Y := by
  classical
  have hex : ∃ I, i0 ≤ I ∧ Y ≤ 2 ^ (2 ^ (4 * I + 4)) := ⟨i0 + Y, by omega, by
    calc Y ≤ 2 ^ Y := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (2 ^ (4 * (i0 + Y) + 4)) := Nat.pow_le_pow_right (by norm_num)
          (le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
  set I := Nat.find hex with hIdef
  obtain ⟨hI0, hIY⟩ := Nat.find_spec hex
  refine ⟨I, hI0, hIY, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) (by exact_mod_cast hY)
  have hlogN : ∀ k : ℕ, Real.log ((2 ^ (2 ^ k) : ℕ) : ℝ) = (2 : ℝ) ^ k * Real.log 2 := by
    intro k; push_cast; rw [Real.log_pow]; push_cast; ring
  rw [hlogN]
  by_cases h : I = i0
  · rw [h]
    have : (2 : ℝ) ^ (4 * i0 + 4) * Real.log 2 ≤ (2 : ℝ) ^ (4 * i0 + 4) * Real.log Y :=
      mul_le_mul_of_nonneg_left hlogY (by positivity)
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ Y by exact_mod_cast (by omega : 1 ≤ Y))]
  · have hprev : ¬ (i0 ≤ I - 1 ∧ Y ≤ 2 ^ (2 ^ (4 * (I - 1) + 4))) :=
      Nat.find_min hex (by omega)
    have hlt : 2 ^ (2 ^ (4 * (I - 1) + 4)) < Y := by
      by_contra hc; exact hprev ⟨by omega, not_lt.mp hc⟩
    have hlt' : Real.log ((2 ^ (2 ^ (4 * (I - 1) + 4)) : ℕ) : ℝ) < Real.log Y :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hlt)
    rw [hlogN] at hlt'
    have e : (2 : ℝ) ^ (4 * I + 4) = 16 * (2 : ℝ) ^ (4 * (I - 1) + 4) := by
      rw [show 4 * I + 4 = 4 + (4 * (I - 1) + 4) by omega, pow_add]; norm_num
    rw [e]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (4 * i0 + 4) * Real.log Y :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith

set_option maxHeartbeats 1000000 in
/-- **E: tightness of `Φ(s) = Σ_{d ∣ s, d > 1} d/m(d)`.** For every `η > 0` there is `M` such that
for all `Y ≥ 2`, the `1/s`-mass of `s ≤ Y` with `Φ(s) > M` is at most `η log Y`. -/
theorem Phi_tight (η : ℝ) (hη : 0 < η) : ∃ M : ℝ, ∀ Y : ℕ, 2 ≤ Y →
    ∑ s ∈ (Icc 1 Y).filter (fun s ↦ M < Phi s), (1 : ℝ) / s ≤ η * Real.log Y := by
  classical
  obtain ⟨hC, hzC⟩ := consts_ok
  set C : ℝ := 1.06
  set z : ℝ := 1.05
  have hz1 : 1 < z := by norm_num
  have hz32 : z ≤ 3 / 2 := by norm_num
  obtain ⟨B, hB0, hBm⟩ := block_mass
  obtain ⟨i0, hi0⟩ : ∃ i0 : ℕ, i0 = 12 := ⟨_, rfl⟩
  set Lam : ℝ := (2 : ℝ) ^ (4 * i0 + 4) + 16 with hLam
  have hLam0 : 0 < Lam := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- irregular constant
  set rr : ℝ := (2 : ℝ) ^ (z - 1) / z ^ (C * Real.log 2) with hrr
  set Airr : ℝ := Real.exp (9 + C2) * Real.exp ((z - 1) * C2) * Real.log 2 ^ (z - 1) * (rr / (1 - rr))
  have hrr0 : 0 < rr := by positivity
  have hrr1 : rr < 1 := by
    rw [hrr, div_lt_one (by positivity), Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
      Real.rpow_def_of_pos (by linarith : (0:ℝ) < z)]
    apply Real.exp_lt_exp.mpr
    nlinarith
  have hAirr : 0 < Airr := by
    have : 0 < 1 - rr := by linarith
    positivity
  -- choose K
  set c : ℝ := 2 * Airr * Lam / η with hc
  have hcpos : 0 < c := by positivity
  have hlogz : 0 < Real.log z := Real.log_pos hz1
  set K : ℝ := max 0 (Real.log c / Real.log z) with hK
  have hK0 : 0 ≤ K := le_max_left _ _
  have hzK : z ^ (-K) ≤ 1 / c := by
    rw [Real.rpow_def_of_pos (by linarith), one_div, ← Real.exp_log hcpos, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have : Real.log c / Real.log z ≤ K := le_max_right _ _
    have := (div_le_iff₀ hlogz).mp this
    nlinarith
  -- regular constant
  set T : ℝ := ((2 ^ (2 ^ (4 * i0)) : ℕ) : ℝ)
  set r : ℝ := (2 : ℝ) ^ (C * Real.log 2 - 3 / 4)
  set A : ℝ := Real.exp (10 + C2) * (1 + B) * Kc * ((2 : ℝ) ^ (K + 1) * Real.log 2 ^ (-(1 / 2 : ℝ))) *
      (r / (1 - r) ^ 2 + 1 / (1 - r))
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hA : 0 ≤ A := by
    have : 0 < 1 - r := by linarith
    have := Kc_nonneg
    positivity
  have hT : 0 ≤ T := by positivity
  set Q : ℝ := T * (1 / Real.log 2 + 1) + A
  have hQ : 0 ≤ Q := by positivity
  refine ⟨max 1 (2 * Lam * Q / η), fun Y hY ↦ ?_⟩
  set M := max 1 (2 * Lam * Q / η) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMQ : 2 * Lam * Q / η ≤ M := le_max_right _ _
  obtain ⟨I, hI0, hYN, hlog⟩ := choose_level i0 Y hY
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ (2 ^ (4 * I + 4)) := ⟨_, rfl⟩
  rw [← hN] at hYN hlog
  have hN2 : 2 ≤ N := le_trans hY hYN
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
  have hirr := irregular_mass_Om N (4 * I + 4) hN2 C K z hz1 hzC hz32
  have hreg := reg_Phi_bound C K hC B hB0 hBm i0 I (by omega) hI0
  rw [← hN] at hreg
  -- split
  calc ∑ s ∈ (Icc 1 Y).filter (fun s ↦ M < Phi s), (1 : ℝ) / s
      ≤ ∑ s ∈ (Icc 1 N).filter (fun s ↦ M < Phi s), (1 : ℝ) / s := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro s hs; simp only [mem_filter, mem_Icc] at hs ⊢; exact ⟨⟨hs.1.1, hs.1.2.trans hYN⟩, hs.2⟩
        · intro _ _ _; positivity
    _ ≤ ∑ s ∈ (Icc 1 N).filter (IrregOm C K (4 * I + 4)), (1 : ℝ) / s +
          ∑ s ∈ (Icc 1 N).filter (fun s ↦ ¬ IrregOm C K (4 * I + 4) s), Phi s * (1 / (s : ℝ)) / M := by
        rw [← sum_filter_add_sum_filter_not ((Icc 1 N).filter (fun s ↦ M < Phi s))
          (IrregOm C K (4 * I + 4))]
        apply _root_.add_le_add
        · apply sum_le_sum_of_subset_of_nonneg
          · intro s hs; simp only [mem_filter] at hs ⊢; exact ⟨hs.1.1, hs.2⟩
          · intro _ _ _; positivity
        · calc ∑ s ∈ ((Icc 1 N).filter (fun s ↦ M < Phi s)).filter (fun s ↦ ¬ IrregOm C K (4 * I + 4) s),
                (1 : ℝ) / s
              ≤ ∑ s ∈ ((Icc 1 N).filter (fun s ↦ M < Phi s)).filter (fun s ↦ ¬ IrregOm C K (4 * I + 4) s),
                  Phi s * (1 / (s : ℝ)) / M := by
                apply sum_le_sum
                intro s hs
                have hPM : M < Phi s := (mem_filter.mp (mem_filter.mp hs).1).2
                have hs0 : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
                rw [le_div_iff₀ (by linarith)]
                nlinarith
            _ ≤ _ := by
                apply sum_le_sum_of_subset_of_nonneg
                · intro s hs; simp only [mem_filter] at hs ⊢; exact ⟨hs.1.1, hs.2⟩
                · intro s _ _; have := Phi_nonneg s; positivity
    _ ≤ Airr * z ^ (-K) * Real.log N + (T * (1 + Real.log N) + A * Real.log N) / M := by
        apply _root_.add_le_add hirr
        rw [← sum_div]
        exact div_le_div_of_nonneg_right hreg (by linarith)
    _ ≤ (η / (2 * Lam)) * Real.log N + (Q * Real.log N) / M := by
        apply _root_.add_le_add
        · have : Airr * z ^ (-K) ≤ η / (2 * Lam) := by
            calc Airr * z ^ (-K) ≤ Airr * (1 / c) := mul_le_mul_of_nonneg_left hzK hAirr.le
              _ = η / (2 * Lam) := by rw [hc]; field_simp
          exact mul_le_mul_of_nonneg_right this hlogN.le
        · apply div_le_div_of_nonneg_right _ (by linarith)
          have h1 : 1 ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
          have : T * 1 ≤ T * (Real.log N / Real.log 2) := mul_le_mul_of_nonneg_left h1 hT
          have e : Q * Real.log N = T * (Real.log N / Real.log 2) + T * Real.log N + A * Real.log N := by
            simp only [Q]; field_simp; try ring
          have e2 : T * (1 + Real.log N) = T * 1 + T * Real.log N := by ring
          rw [e, e2]; linarith
    _ ≤ (η / (2 * Lam)) * Real.log N + (η / (2 * Lam)) * Real.log N := by
        apply _root_.add_le_add le_rfl
        rw [div_le_iff₀ (by linarith)]
        have hm : 2 * Lam * Q ≤ M * η := by rw [div_le_iff₀ hη] at hMQ; linarith
        have h2 := mul_le_mul_of_nonneg_right hm hlogN.le
        have e0 : η / (2 * Lam) * Real.log N * M = (M * η * Real.log N) / (2 * Lam) := by ring
        rw [e0, le_div_iff₀ (by positivity)]
        have e1 : Q * Real.log N * (2 * Lam) = 2 * Lam * Q * Real.log N := by ring
        rw [e1]; exact h2
    _ = (η / Lam) * Real.log N := by field_simp; ring
    _ ≤ (η / Lam) * (Lam * Real.log Y) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = η * Real.log Y := by field_simp

end Erdos456E

