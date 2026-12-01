import Mathlib

/-!
# Divergence of `∑ ‖x_n θ‖` for sequences with linear gaps (Korsky, Prop 3.5 with F = 1)

`nd x = |x - round x|` is the distance to the nearest integer. For irrational `θ`, the record minima of
`nd (h θ)` satisfy `(h + h') nd (h θ) > 1` for consecutive records `h < h'` (an elementary two-term
argument, no continued fractions). Hence `ψ N = min_{1 ≤ h ≤ N+1} nd (h θ)` has divergent sum, and a
sequence with gaps `x_{n+1} - x_n ≤ K (n+1)` has `nd (x_n θ) + nd (x_{n+1} θ) ≥ ψ (K (n+1))`, so
`∑ nd (x_n θ)` diverges. This follows Liam Price's Lemma 3.1 and replaces Korsky's Lemma 3.4.
-/

open Finset

namespace E876

/-- Distance to the nearest integer. -/
noncomputable def nd (x : ℝ) : ℝ := |x - round x|

lemma nd_nonneg (x : ℝ) : 0 ≤ nd x := abs_nonneg _

lemma nd_le (x : ℝ) (z : ℤ) : nd x ≤ |x - z| := round_le x z

lemma nd_sub_le (x y : ℝ) : nd (x - y) ≤ nd x + nd y := by
  calc nd (x - y) ≤ |x - y - ((round x - round y : ℤ) : ℝ)| := nd_le _ _
    _ = |(x - round x) - (y - round y)| := by push_cast; ring_nf
    _ ≤ nd x + nd y := abs_sub _ _

lemma nd_add_le (x y : ℝ) : nd (x + y) ≤ nd x + nd y := by
  calc nd (x + y) ≤ |x + y - ((round x + round y : ℤ) : ℝ)| := nd_le _ _
    _ = |(x - round x) + (y - round y)| := by push_cast; ring_nf
    _ ≤ nd x + nd y := abs_add_le _ _

lemma nd_pos {θ : ℝ} (hθ : Irrational θ) {h : ℕ} (hh : 0 < h) : 0 < nd (h * θ) := by
  rcases (nd_nonneg _).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have h0 : (h : ℝ) * θ = round ((h : ℝ) * θ) := by
      have := heq.symm; unfold nd at this; rw [abs_eq_zero, sub_eq_zero] at this; exact this
    apply hθ
    refine ⟨(round ((h : ℝ) * θ) : ℚ) / h, ?_⟩
    push_cast
    rw [← h0]; field_simp

/-- Consecutive records: if `h < h'`, `nd (h' θ) < nd (h θ)` and every `1 ≤ m < h'` has
`nd (m θ) ≥ nd (h θ)`, then `(h + h') nd (h θ) > 1`. -/
theorem record_bound {θ : ℝ} (hθ : Irrational θ) {h h' : ℕ} (h1 : 1 ≤ h) (hhh' : h < h')
    (hlt : nd (h' * θ) < nd (h * θ))
    (hmin : ∀ m : ℕ, 1 ≤ m → m < h' → nd (h * θ) ≤ nd (m * θ)) :
    1 < ((h : ℝ) + h') * nd (h * θ) := by
  set p := round ((h : ℝ) * θ)
  set p' := round ((h' : ℝ) * θ)
  set e := (h : ℝ) * θ - p with he
  set e' := (h' : ℝ) * θ - p' with he'
  have hδ : nd (h * θ) = |e| := rfl
  have ht : nd (h' * θ) = |e'| := rfl
  have hepos : 0 < |e'| := ht ▸ nd_pos hθ (by omega)
  -- the difference `h' - h` would beat the record if the errors had the same sign
  have hsame : ¬ (0 ≤ e * e') := by
    intro hprod
    have hm := hmin (h' - h) (by omega) (by omega)
    have hcast : ((h' - h : ℕ) : ℝ) = h' - h := by rw [Nat.cast_sub hhh'.le]
    have : nd (((h' - h : ℕ) : ℝ) * θ) ≤ |e' - e| := by
      rw [hcast]
      calc nd (((h' : ℝ) - h) * θ) ≤ |((h' : ℝ) - h) * θ - ((p' - p : ℤ) : ℝ)| := nd_le _ _
        _ = |e' - e| := by rw [he, he']; push_cast; ring_nf
    have hlt' : |e' - e| < |e| := by
      rw [hδ, ht] at hlt
      rcases le_total 0 e with h0 | h0
      · have : 0 ≤ e' := by
          by_contra hneg; push Not at hneg
          rcases h0.lt_or_eq with h0 | h0
          · nlinarith
          · rw [← h0] at hlt; simp at hlt; linarith [abs_nonneg e']
        rw [abs_of_nonneg h0, abs_of_nonneg this] at hlt
        rw [abs_of_nonneg h0, abs_lt]
        rw [abs_of_nonneg this] at hepos
        constructor <;> linarith
      · have : e' ≤ 0 := by
          by_contra hpos; push Not at hpos
          rcases h0.lt_or_eq with h0 | h0
          · nlinarith
          · rw [h0] at hlt; simp at hlt; linarith [abs_nonneg e']
        rw [abs_of_nonpos h0, abs_of_nonpos this] at hlt
        rw [abs_of_nonpos h0, abs_lt]
        rw [abs_of_nonpos this] at hepos
        constructor <;> linarith
    rw [hδ] at hm
    linarith
  push Not at hsame
  -- opposite signs: `h e' - h' e` is a nonzero integer of size `h |e'| + h' |e|`
  have hint : (h : ℝ) * e' - h' * e = ((h' * p - h * p' : ℤ) : ℝ) := by
    rw [he, he']; push_cast; ring
  have hne : (h' : ℤ) * p - h * p' ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hint
    have : (h : ℝ) * e' = h' * e := by linarith
    have hh0 : (0 : ℝ) < h := by exact_mod_cast h1
    have hh0' : (0 : ℝ) < h' := by exact_mod_cast (show 0 < h' by omega)
    have : 0 ≤ e * e' := by
      have he'2 : e' = (h' / h) * e := by field_simp; linarith [this]
      rw [he'2, show e * ((h' : ℝ) / h * e) = (h' / h) * e ^ 2 by ring]
      positivity
    linarith
  have hge : (1 : ℝ) ≤ |(h : ℝ) * e' - h' * e| := by
    rw [hint]
    exact_mod_cast Int.one_le_abs hne
  have habs : |(h : ℝ) * e' - h' * e| = h * |e'| + h' * |e| := by
    have hh0 : (0 : ℝ) ≤ h := by positivity
    have hh0' : (0 : ℝ) ≤ h' := by positivity
    rcases lt_or_gt_of_ne (show e ≠ 0 by intro h0; rw [h0] at hsame; simp at hsame) with h0 | h0
    · have : 0 < e' := by nlinarith
      rw [abs_of_neg h0, abs_of_pos this, abs_of_nonneg (by nlinarith)]; ring
    · have : e' < 0 := by nlinarith
      rw [abs_of_pos h0, abs_of_neg this, abs_of_nonpos (by nlinarith)]; ring
  rw [hδ]
  rw [hδ, ht] at hlt
  have hh1 : (0 : ℝ) < h := by exact_mod_cast h1
  nlinarith

/-- For a strictly increasing positive sequence, `∑ (r_{j+1} - r_j) / (r_j + r_{j+1})` is unbounded. -/
theorem ratio_sum_unbounded (r : ℕ → ℕ) (hr : StrictMono r) (h0 : 1 ≤ r 0) (B : ℝ) :
    ∃ J, B < ∑ j ∈ range J, ((r (j + 1) : ℝ) - r j) / ((r j : ℝ) + r (j + 1)) := by
  by_contra hcon
  push Not at hcon
  set w : ℕ → ℝ := fun j ↦ ((r (j + 1) : ℝ) - r j) / ((r j : ℝ) + r (j + 1)) with hw
  have hpos : ∀ j, (1 : ℝ) ≤ r j := fun j ↦ by
    have := hr.monotone (Nat.zero_le j); exact_mod_cast h0.trans this
  have hwnn : ∀ j, 0 ≤ w j := fun j ↦ by
    have := hr (Nat.lt_succ_self j)
    have : (r j : ℝ) < r (j + 1) := by exact_mod_cast this
    apply div_nonneg <;> linarith [hpos j]
  -- big jumps contribute at least 1/2 each, so there are finitely many
  have hbig : ∀ J, ((range J).filter fun j ↦ 3 * r j ≤ r (j + 1)).card * (1 / 2 : ℝ) ≤ B := by
    intro J
    calc ((range J).filter fun j ↦ 3 * r j ≤ r (j + 1)).card * (1 / 2 : ℝ)
        = ∑ j ∈ (range J).filter (fun j ↦ 3 * r j ≤ r (j + 1)), (1 / 2 : ℝ) := by simp
      _ ≤ ∑ j ∈ (range J).filter (fun j ↦ 3 * r j ≤ r (j + 1)), w j := by
          apply sum_le_sum
          intro j hj
          have h3 : (3 : ℝ) * r j ≤ r (j + 1) := by exact_mod_cast (mem_filter.mp hj).2
          rw [hw, le_div_iff₀ (by linarith [hpos j, hpos (j + 1)])]
          linarith
      _ ≤ ∑ j ∈ range J, w j := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun j _ _ ↦ hwnn j)
      _ ≤ B := hcon J
  -- so beyond some `j₀` every step is small
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ j, j₀ ≤ j → r (j + 1) < 3 * r j := by
    by_contra hno
    push Not at hno
    -- infinitely many big jumps: pick `⌈2B⌉ + 1` of them
    have hinf : ∀ k, ∃ J, k ≤ ((range J).filter fun j ↦ 3 * r j ≤ r (j + 1)).card := by
      intro k
      induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨J, hJ⟩ := ih
        obtain ⟨j, hjJ, hj⟩ := hno J
        refine ⟨j + 1, le_trans (Nat.succ_le_succ hJ) ?_⟩
        rw [range_add_one, filter_insert, if_pos hj, card_insert_of_notMem (by simp)]
        exact Nat.succ_le_succ (card_le_card (filter_subset_filter _ (range_subset_range.mpr hjJ)))
    obtain ⟨J, hJ⟩ := hinf (Nat.ceil (2 * B) + 1)
    have := hbig J
    have h1 : (Nat.ceil (2 * B) + 1 : ℝ) ≤
        ((range J).filter fun j ↦ 3 * r j ≤ r (j + 1)).card := by exact_mod_cast hJ
    have h2 := Nat.le_ceil (2 * B)
    linarith
  -- small steps: `log r_{j+1} - log r_j ≤ 4 w_j`
  have hlog : ∀ j, j₀ ≤ j → Real.log (r (j + 1)) - Real.log (r j) ≤ 4 * w j := by
    intro j hj
    have hrj := hpos j
    have hrj1 := hpos (j + 1)
    have h3 : (r (j + 1) : ℝ) < 3 * r j := by exact_mod_cast hj₀ j hj
    rw [← Real.log_div (by linarith) (by linarith)]
    have hx : Real.log ((r (j + 1) : ℝ) / r j) ≤ (r (j + 1) : ℝ) / r j - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have : (r (j + 1) : ℝ) / r j - 1 ≤ 4 * w j := by
      rw [hw, div_sub_one (by linarith), mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
      have : (r j : ℝ) < r (j + 1) := by exact_mod_cast hr (Nat.lt_succ_self j)
      nlinarith
    linarith
  -- telescoping contradicts `r J → ∞`
  have htel : ∀ J, Real.log (r (j₀ + J)) - Real.log (r j₀) ≤ 4 * B := by
    intro J
    have hsum : Real.log (r (j₀ + J)) - Real.log (r j₀) =
        ∑ i ∈ range J, (Real.log (r (j₀ + i + 1)) - Real.log (r (j₀ + i))) := by
      have := Finset.sum_range_sub (fun i ↦ Real.log (r (j₀ + i))) J
      simp only [add_zero, ← add_assoc] at this
      exact this.symm
    rw [hsum]
    calc ∑ i ∈ range J, (Real.log (r (j₀ + i + 1)) - Real.log (r (j₀ + i)))
        ≤ ∑ i ∈ range J, 4 * w (j₀ + i) := sum_le_sum fun i _ ↦ hlog _ (by omega)
      _ = 4 * ∑ i ∈ range J, w (j₀ + i) := by rw [mul_sum]
      _ ≤ 4 * ∑ j ∈ range (j₀ + J), w j := by
          gcongr
          have : ∑ i ∈ range J, w (j₀ + i) = ∑ j ∈ Ico j₀ (j₀ + J), w j := by
            rw [sum_Ico_eq_sum_range]; simp
          rw [this]
          exact sum_le_sum_of_subset_of_nonneg (by intro x hx; simp at hx ⊢; omega)
            (fun j _ _ ↦ hwnn j)
      _ ≤ 4 * B := by linarith [hcon (j₀ + J)]
  -- but `r (j₀ + J) ≥ J`
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, Real.exp (4 * B + Real.log (r j₀)) < J := exists_nat_gt _
  have hrJ : (J : ℝ) ≤ r (j₀ + J) := by
    have h1 : j₀ + J ≤ r (j₀ + J) := hr.id_le (j₀ + J)
    exact_mod_cast (show J ≤ r (j₀ + J) by omega)
  have := htel J
  have hlogJ : Real.log (r (j₀ + J)) ≤ 4 * B + Real.log (r j₀) := by linarith
  have := Real.exp_le_exp.mpr hlogJ
  rw [Real.exp_log (by linarith [hpos (j₀ + J)])] at this
  linarith

/-- `ψ N = min_{1 ≤ h ≤ N+1} nd (h θ)`. -/
noncomputable def psi (θ : ℝ) (N : ℕ) : ℝ :=
  (Icc 1 (N + 1)).inf' ⟨1, by simp⟩ fun h : ℕ ↦ nd (h * θ)

lemma psi_le {θ : ℝ} {N h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ N + 1) : psi θ N ≤ nd (h * θ) :=
  inf'_le _ (by simp [h1, h2])

lemma psi_attained (θ : ℝ) (N : ℕ) : ∃ h, 1 ≤ h ∧ h ≤ N + 1 ∧ psi θ N = nd (h * θ) := by
  obtain ⟨h, hmem, heq⟩ := exists_mem_eq_inf' (s := Icc 1 (N + 1)) ⟨1, by simp⟩
    (fun h : ℕ ↦ nd (h * θ))
  simp only [mem_Icc] at hmem
  exact ⟨h, hmem.1, hmem.2, heq⟩

lemma psi_antitone (θ : ℝ) : Antitone (psi θ) := fun N M hNM ↦
  inf'_mono _ (Icc_subset_Icc le_rfl (by omega)) _

lemma psi_pos {θ : ℝ} (hθ : Irrational θ) (N : ℕ) : 0 < psi θ N := by
  obtain ⟨h, h1, -, heq⟩ := psi_attained θ N
  rw [heq]; exact nd_pos hθ (by omega)

/-- One record step: `ψ` is constant on `[N, N')` and `(N + 1 + N' + 1) ψ N > 1`. -/
lemma psi_step {θ : ℝ} (hθ : Irrational θ) (N : ℕ) :
    ∃ N', N < N' ∧ (∀ M, N ≤ M → M < N' → psi θ M = psi θ N) ∧
      1 < ((N : ℝ) + 1 + (N' + 1)) * psi θ N := by
  classical
  set δ := psi θ N with hδ
  have hδ0 : 0 < δ := psi_pos hθ N
  have hex : ∃ m, N + 1 < m ∧ nd (m * θ) < δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hn0 : 0 < n := by
      have : (0 : ℝ) < n := lt_trans (by positivity) hn
      exact_mod_cast this
    obtain ⟨k, hk0, hkn, hk⟩ := Real.exists_nat_abs_mul_sub_round_le θ hn0
    have hkδ : nd (k * θ) < δ := by
      calc nd (k * θ) ≤ 1 / ((n : ℝ) + 1) := hk
        _ < 1 / (n : ℝ) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
        _ < δ := by rw [div_lt_iff₀ (by positivity)] at hn ⊢; linarith [mul_comm δ (n : ℝ)]
    refine ⟨k, ?_, hkδ⟩
    by_contra hle
    push Not at hle
    exact absurd (psi_le (θ := θ) (by omega) hle) (not_le.mpr hkδ)
  set h' := Nat.find hex with hh'
  have hh'spec := Nat.find_spec hex
  obtain ⟨h, h1, hN, hheq⟩ := psi_attained θ N
  have hmin : ∀ m : ℕ, 1 ≤ m → m < h' → nd (h * θ) ≤ nd (m * θ) := by
    intro m hm1 hmh'
    rw [← hheq]
    by_cases hmN : m ≤ N + 1
    · exact psi_le hm1 hmN
    · have := Nat.find_min hex hmh'
      push Not at this
      exact this (by omega)
  have hrec := record_bound hθ h1 (by omega) (by rw [← hheq]; exact hh'spec.2) hmin
  refine ⟨h' - 1, by omega, fun M hNM hMN' ↦ le_antisymm (psi_antitone θ hNM) ?_, ?_⟩
  · obtain ⟨m, hm1, hmM, hmeq⟩ := psi_attained θ M
    rw [hmeq, hδ, hheq]
    exact hmin m hm1 (by omega)
  · rw [← hheq] at hrec
    have hcast : ((h' - 1 : ℕ) : ℝ) + 1 = h' := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have : (h : ℝ) ≤ N + 1 := by exact_mod_cast hN
    nlinarith

/-- `∑ ψ` diverges for irrational `θ`. -/
theorem psi_sum_unbounded {θ : ℝ} (hθ : Irrational θ) (B : ℝ) :
    ∃ M, B < ∑ m ∈ range M, psi θ m := by
  classical
  choose nxt hnxt hconst hbound using psi_step hθ
  let Ns : ℕ → ℕ := fun j ↦ nxt^[j] 0
  have hNs : ∀ j, Ns (j + 1) = nxt (Ns j) := fun j ↦ Function.iterate_succ_apply' nxt j 0
  have hmono : StrictMono Ns := strictMono_nat_of_lt_succ fun j ↦ by rw [hNs]; exact hnxt _
  obtain ⟨J, hJ⟩ := ratio_sum_unbounded (fun j ↦ Ns j + 1) (fun a b hab ↦ by
    have := hmono hab; simp only; omega) (by simp) B
  refine ⟨Ns J, lt_of_lt_of_le hJ ?_⟩
  -- block decomposition
  have key : ∀ J, ∑ j ∈ range J, (((Ns (j + 1) + 1 : ℕ) : ℝ) - ((Ns j + 1 : ℕ) : ℝ)) /
      (((Ns j + 1 : ℕ) : ℝ) + ((Ns (j + 1) + 1 : ℕ) : ℝ)) ≤ ∑ m ∈ range (Ns J), psi θ m := by
    intro J
    induction J with
    | zero => simp [Ns]
    | succ J ih =>
      rw [sum_range_succ, ← sum_range_add_sum_Ico _ (hmono.monotone (Nat.le_succ J))]
      refine add_le_add ih ?_
      have hblock : ∑ m ∈ Ico (Ns J) (Ns (J + 1)), psi θ m =
          ((Ns (J + 1) : ℝ) - Ns J) * psi θ (Ns J) := by
        rw [sum_congr rfl fun m hm ↦ hconst (Ns J) m (mem_Ico.mp hm).1
          (by rw [← hNs]; exact (mem_Ico.mp hm).2)]
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (hmono.monotone (Nat.le_succ J))]
      rw [hblock]
      have hb := hbound (Ns J)
      rw [← hNs] at hb
      have hlt : (Ns J : ℝ) < Ns (J + 1) := by exact_mod_cast hmono (Nat.lt_succ_self J)
      have hpos : (0 : ℝ) < (Ns J : ℝ) + 1 + (Ns (J + 1) + 1) := by positivity
      push_cast
      rw [div_le_iff₀ (by linarith)]
      nlinarith [psi_pos hθ (Ns J)]
  exact key J

/-- Korsky, Proposition 3.5 with `F = 1`: an increasing sequence with gaps at most `K (n + 1)` from
some point on has `∑ nd (x_n θ)` unbounded for every irrational `θ`. -/
theorem phase_sum_unbounded (x : ℕ → ℕ) (hx : StrictMono x) (K n₀ : ℕ) (hK : 1 ≤ K)
    (hgap : ∀ n, n₀ ≤ n → x (n + 1) ≤ x n + K * (n + 1)) {θ : ℝ} (hθ : Irrational θ) (B : ℝ) :
    ∃ M, B < ∑ n ∈ range M, nd (x n * θ) := by
  -- each gap is controlled by `ψ (K (n + 1))`
  have hpair : ∀ n, n₀ ≤ n → psi θ (K * (n + 1)) ≤ nd (x n * θ) + nd (x (n + 1) * θ) := by
    intro n hn
    have hg1 : 1 ≤ x (n + 1) - x n := by have := hx (show n < n + 1 by omega); omega
    have hgK : x (n + 1) - x n ≤ K * (n + 1) + 1 := by have := hgap n hn; omega
    calc psi θ (K * (n + 1)) ≤ nd (((x (n + 1) - x n : ℕ) : ℝ) * θ) := psi_le hg1 hgK
      _ = nd ((x (n + 1) : ℝ) * θ - (x n : ℝ) * θ) := by
          rw [Nat.cast_sub (hx (Nat.lt_succ_self n)).le, sub_mul]
      _ ≤ nd (x (n + 1) * θ) + nd (x n * θ) := nd_sub_le _ _
      _ = _ := add_comm _ _
  -- blocks of `ψ`
  have hblock : ∀ a b, ∑ m ∈ Ico (K * a) (K * b), psi θ m ≤ K * ∑ n ∈ Ico a b, psi θ (K * n) := by
    intro a b
    induction b with
    | zero => simp [Ico_eq_empty_of_le]
    | succ b ih =>
      rcases le_or_gt a b with hab | hab
      · have hlast : ∑ m ∈ Ico (K * b) (K * (b + 1)), psi θ m ≤ K * psi θ (K * b) := by
          calc ∑ m ∈ Ico (K * b) (K * (b + 1)), psi θ m ≤ ∑ _m ∈ Ico (K * b) (K * (b + 1)),
                psi θ (K * b) := sum_le_sum fun m hm ↦ psi_antitone θ (mem_Ico.mp hm).1
            _ = K * psi θ (K * b) := by
                rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
                congr 1
                rw [show K * (b + 1) - K * b = K by rw [Nat.mul_succ]; omega]
        calc ∑ m ∈ Ico (K * a) (K * (b + 1)), psi θ m
            = ∑ m ∈ Ico (K * a) (K * b), psi θ m + ∑ m ∈ Ico (K * b) (K * (b + 1)), psi θ m :=
              (sum_Ico_consecutive _ (Nat.mul_le_mul_left K hab)
                (Nat.mul_le_mul_left K (Nat.le_succ b))).symm
          _ ≤ K * ∑ n ∈ Ico a b, psi θ (K * n) + K * psi θ (K * b) := add_le_add ih hlast
          _ = K * ∑ n ∈ Ico a (b + 1), psi θ (K * n) := by rw [sum_Ico_succ_top hab, mul_add]
      · rw [Ico_eq_empty_of_le (Nat.mul_le_mul_left K hab), Ico_eq_empty_of_le hab]
        simp
  obtain ⟨M₀, hM₀⟩ := psi_sum_unbounded hθ
    (K * (2 * B + 2 * ∑ n ∈ range (n₀ + 1), nd (x n * θ)) + ∑ m ∈ range (K * (n₀ + 1)), psi θ m)
  refine ⟨M₀ + n₀ + 2, ?_⟩
  set S := ∑ n ∈ range (M₀ + n₀ + 2), nd (x n * θ) with hS
  have hnn : ∀ n, 0 ≤ nd (x n * θ) := fun n ↦ nd_nonneg _
  -- `∑_{n₀ ≤ n < M₀ + n₀ + 1} ψ (K (n + 1)) ≤ 2 S`
  have h1 : ∑ n ∈ Ico n₀ (M₀ + n₀ + 1), psi θ (K * (n + 1)) ≤ 2 * S := by
    calc ∑ n ∈ Ico n₀ (M₀ + n₀ + 1), psi θ (K * (n + 1))
        ≤ ∑ n ∈ Ico n₀ (M₀ + n₀ + 1), (nd (x n * θ) + nd (x (n + 1) * θ)) :=
          sum_le_sum fun n hn ↦ hpair n (mem_Ico.mp hn).1
      _ ≤ ∑ n ∈ range (M₀ + n₀ + 1), (nd (x n * θ) + nd (x (n + 1) * θ)) :=
          sum_le_sum_of_subset_of_nonneg (by intro n; simp)
            (fun n _ _ ↦ add_nonneg (hnn n) (hnn _))
      _ = ∑ n ∈ range (M₀ + n₀ + 1), nd (x n * θ) +
            ∑ n ∈ range (M₀ + n₀ + 1), nd (x (n + 1) * θ) := sum_add_distrib
      _ ≤ S + S := by
          gcongr
          · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
              (fun n _ _ ↦ hnn n)
          · rw [hS, sum_range_succ' _ (M₀ + n₀ + 1)]
            linarith [hnn 0]
      _ = 2 * S := by ring
  -- `∑_{K(n₀+1) ≤ m < K(M₀+n₀+2)} ψ m ≤ K ∑ ψ (K (n + 1))`
  have h2 : ∑ m ∈ Ico (K * (n₀ + 1)) (K * (M₀ + n₀ + 2)), psi θ m ≤
      K * ∑ n ∈ Ico n₀ (M₀ + n₀ + 1), psi θ (K * (n + 1)) := by
    have e : ∑ n ∈ Ico n₀ (M₀ + n₀ + 1), psi θ (K * (n + 1)) =
        ∑ n ∈ Ico (n₀ + 1) (M₀ + n₀ + 1 + 1), psi θ (K * n) :=
      sum_Ico_add' (fun n ↦ psi θ (K * n)) n₀ (M₀ + n₀ + 1) 1
    rw [e]
    exact hblock _ _
  have h3 : ∑ m ∈ range M₀, psi θ m ≤
      ∑ m ∈ range (K * (n₀ + 1)), psi θ m + ∑ m ∈ Ico (K * (n₀ + 1)) (K * (M₀ + n₀ + 2)), psi θ m := by
    rw [sum_range_add_sum_Ico _ (by nlinarith)]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by nlinarith))
      (fun m _ _ ↦ (psi_pos hθ m).le)
  have hS0 : ∑ n ∈ range (n₀ + 1), nd (x n * θ) ≤ S :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun n _ _ ↦ hnn n)
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hT0 : 0 ≤ ∑ n ∈ range (n₀ + 1), nd (x n * θ) := sum_nonneg fun n _ ↦ hnn n
  have hlt : (K : ℝ) * (2 * B + 2 * ∑ n ∈ range (n₀ + 1), nd (x n * θ)) < (K : ℝ) * (2 * S) := by
    nlinarith
  have := lt_of_mul_lt_mul_left hlt hK'.le
  linarith

end E876
