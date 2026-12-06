import Mathlib

namespace E761Aff

open Finset

variable {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- **Cauchy–Schwarz cover bound.** Rows of degree `d` with pairwise codegree at most `1`: any `s`
distinct rows have at least `s d² / (d + s)` neighbours. -/
lemma cover_bound (P : R → C → Prop) [∀ r c, Decidable (P r c)] (d : ℕ)
    (hdeg : ∀ r, (univ.filter fun c => P r c).card = d)
    (hco : ∀ r r', r ≠ r' → (univ.filter fun c => P r c ∧ P r' c).card ≤ 1)
    {s : ℕ} (u : Fin s → R) (hu : Function.Injective u) :
    s * d ^ 2 ≤ (univ.filter fun c => ∃ x, P (u x) c).card * (s + d) := by
  set N := univ.filter fun c => ∃ x, P (u x) c
  let X : C → ℕ := fun c => ∑ x : Fin s, if P (u x) c then 1 else 0
  have hX0 : ∀ c ∉ N, X c = 0 := by
    intro c hc
    refine sum_eq_zero fun x _ => ?_
    have : ¬ P (u x) c := fun h => hc (mem_filter.mpr ⟨mem_univ _, x, h⟩)
    simp [this]
  have h1 : ∑ c, X c = s * d := by
    simp only [X]
    rw [sum_comm]
    have : ∀ x : Fin s, ∑ c : C, (if P (u x) c then 1 else 0) = d := fun x => by
      rw [← hdeg (u x), card_filter]
    simp [this]
  have h2 : ∑ c, X c ^ 2 ≤ s * (s + d) := by
    have hsq : ∀ c, X c ^ 2 = ∑ x : Fin s, ∑ y : Fin s,
        (if P (u x) c ∧ P (u y) c then 1 else 0) := fun c => by
      simp only [X, sq, sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hx : P (u x) c <;> by_cases hy : P (u y) c <;> simp [hx, hy]
    simp only [hsq]
    rw [sum_comm]
    have hrow : ∀ x : Fin s, ∑ c : C, ∑ y : Fin s, (if P (u x) c ∧ P (u y) c then 1 else 0) ≤
        s + d := by
      intro x
      rw [sum_comm]
      calc _ ≤ ∑ y : Fin s, (1 + if x = y then d else 0) := by
            refine sum_le_sum fun y _ => ?_
            rw [← card_filter]
            by_cases hxy : x = y
            · subst hxy
              simp only [and_self, if_true]
              rw [hdeg]
              omega
            · simp only [hxy, if_false, add_zero]
              exact hco _ _ (fun h => hxy (hu h))
        _ = s + d := by
            rw [sum_add_distrib]
            simp
    calc _ ≤ ∑ _x : Fin s, (s + d) := sum_le_sum fun x _ => hrow x
      _ = s * (s + d) := by simp
  have hN1 : ∑ c ∈ N, X c = s * d := by
    rw [← h1]
    exact (sum_subset (subset_univ N) fun c _ hc => hX0 c hc)
  have hN2 : ∑ c ∈ N, X c ^ 2 ≤ s * (s + d) :=
    (sum_le_sum_of_subset (subset_univ N)).trans h2
  have hcs := sq_sum_le_card_mul_sum_sq (s := N) (f := X)
  rw [hN1] at hcs
  rcases Nat.eq_zero_or_pos s with hs | hs
  · simp [hs]
  have : s * (s * d ^ 2) ≤ s * (N.card * (s + d)) := by
    calc s * (s * d ^ 2) = (s * d) ^ 2 := by ring
      _ ≤ N.card * ∑ c ∈ N, X c ^ 2 := hcs
      _ ≤ N.card * (s * (s + d)) := Nat.mul_le_mul_left _ hN2
      _ = s * (N.card * (s + d)) := by ring
  exact Nat.le_of_mul_le_mul_left this hs

/-- Edges between rows `u` and distinct columns `w`: at least `|T|` minus the uncovered columns. -/
lemma edges_ge (P : R → C → Prop) [∀ r c, Decidable (P r c)] {s t : ℕ} (u : Fin s → R)
    (w : Fin t → C) (hw : Function.Injective w) :
    t ≤ (∑ y : Fin t, ∑ x : Fin s, if P (u x) (w y) then 1 else 0) +
      (Fintype.card C - (univ.filter fun c => ∃ x, P (u x) c).card) := by
  set N := univ.filter fun c => ∃ x, P (u x) c
  have hcov : ∀ y, w y ∈ N → 1 ≤ ∑ x : Fin s, if P (u x) (w y) then 1 else 0 := by
    intro y hy
    obtain ⟨x, hx⟩ := (mem_filter.mp hy).2
    exact le_trans (by simp [hx]) (single_le_sum (f := fun x => if P (u x) (w y) then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ x))
  have hmiss : (univ.filter fun y => w y ∉ N).card ≤ Fintype.card C - N.card := by
    rw [← card_compl]
    exact card_le_card_of_injOn w (fun y hy => by simpa using (mem_filter.mp hy).2)
      (fun a _ b _ h => hw h)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
    (fun y => w y ∈ N)
  have hin : (univ.filter fun y => w y ∈ N).card ≤
      ∑ y : Fin t, ∑ x : Fin s, if P (u x) (w y) then 1 else 0 := by
    rw [card_eq_sum_ones, sum_filter]
    exact sum_le_sum fun y _ => by
      split_ifs with h
      · exact hcov y h
      · exact Nat.zero_le _
  simp only [card_univ, Fintype.card_fin] at hsplit
  omega

/-- Point–line incidence of the affine plane over `ZMod p`: `(a, b)` meets `(c, e)` iff `b + e = a c`. -/
def aff (p : ℕ) (r c : ZMod p × ZMod p) : Prop := r.2 + c.2 = r.1 * c.1

instance (p : ℕ) [NeZero p] (r c : ZMod p × ZMod p) : Decidable (aff p r c) := by
  unfold aff; infer_instance

lemma aff_deg (p : ℕ) [NeZero p] (r : ZMod p × ZMod p) :
    (univ.filter fun c => aff p r c).card = p := by
  have : (univ.filter fun c => aff p r c) =
      univ.map ⟨fun x : ZMod p => (x, r.1 * x - r.2), fun x y h => congrArg Prod.fst h⟩ := by
    ext ⟨c, e⟩
    rw [mem_filter, mem_map]
    simp only [mem_univ, true_and]
    unfold aff
    constructor
    · intro h
      refine ⟨c, ?_⟩
      show (c, r.1 * c - r.2) = (c, e)
      rw [← (show r.2 + e = r.1 * c from h)]
      congr 1
      ring
    · rintro ⟨x, hx⟩
      have hx' : (x, r.1 * x - r.2) = (c, e) := hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx'
      show r.2 + (r.1 * x - r.2) = r.1 * x
      ring
  rw [this, card_map, card_univ, ZMod.card]

lemma aff_co (p : ℕ) [Fact p.Prime] (r r' : ZMod p × ZMod p) (hr : r ≠ r') :
    (univ.filter fun c => aff p r c ∧ aff p r' c).card ≤ 1 := by
  rw [card_le_one]
  intro c hc c' hc'
  rw [mem_filter] at hc hc'
  unfold aff at hc hc'
  obtain ⟨-, h1, h2⟩ := hc
  obtain ⟨-, h3, h4⟩ := hc'
  have k1 : (r.1 - r'.1) * c.1 = r.2 - r'.2 := by linear_combination h2 - h1
  have k2 : (r.1 - r'.1) * c'.1 = r.2 - r'.2 := by linear_combination h4 - h3
  by_cases ha : r.1 = r'.1
  · exfalso
    apply hr
    have : r.2 = r'.2 := by
      have := k1
      rw [ha, sub_self, zero_mul] at this
      exact (sub_eq_zero.mp this.symm)
    exact Prod.ext ha this
  · have hc1 : c.1 = c'.1 := by
      have : (r.1 - r'.1) * (c.1 - c'.1) = 0 := by linear_combination k1 - k2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) ha
      · exact sub_eq_zero.mp h
    have hc2 : c.2 = c'.2 := by
      have : c.2 = r.1 * c.1 - r.2 := by rw [← h1]; ring
      have h' : c'.2 = r.1 * c'.1 - r.2 := by rw [← h3]; ring
      rw [this, h', hc1]
    exact Prod.ext hc1 hc2

/-- Any `s ≥ 1` distinct rows with `p³ ≤ s²` leave fewer than `s` columns uncovered. -/
lemma miss_lt (p : ℕ) [Fact p.Prime] {s : ℕ} (u : Fin s → ZMod p × ZMod p)
    (hu : Function.Injective u) (hs1 : 1 ≤ s) (hs : p ^ 3 ≤ s ^ 2) :
    Fintype.card (ZMod p × ZMod p) - (univ.filter fun c => ∃ x, aff p (u x) c).card < s := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcov := cover_bound (aff p) p (aff_deg p) (aff_co p) u hu
  set N := (univ.filter fun c => ∃ x, aff p (u x) c).card
  have hC : Fintype.card (ZMod p × ZMod p) = p * p := by simp [ZMod.card]
  have hNle : N ≤ p * p := hC ▸ card_le_univ _
  rw [hC]
  by_contra h
  have hNs : N + s ≤ p * p := by omega
  have := Nat.mul_le_mul_right (s + p) hNs
  nlinarith

abbrev Pos {n t : ℕ} (adj : Fin n → Fin n → Prop) (f g : Fin t → Fin n) :=
  {q : Fin t × Fin t // adj (f q.1) (g q.2)}

/-- Identify `Fin (p * p)` with the affine plane. -/
noncomputable def eqv (p : ℕ) [NeZero p] : Fin (p * p) ≃ ZMod p × ZMod p :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

/-- Keep `(i, j) ~ (j, l)` iff the point `i` lies on the line `l` (independent of `j`). -/
def Kaff (p : ℕ) [NeZero p] (i _j l : Fin (p * p)) : Prop := aff p (eqv p i) (eqv p l)

open Classical in
/-- Every `ms × ms` grid of the affine rule keeps at least `m (ms - s)` edges. -/
lemma aff_dense (p : ℕ) [Fact p.Prime] {m s : ℕ} (hs1 : 1 ≤ s) (hs : p ^ 3 ≤ s ^ 2)
    (j : Fin (p * p)) (f g : Fin (m * s) → Fin (p * p)) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    m * (m * s - s) ≤ Fintype.card (Pos (fun i l => Kaff p i j l) f g) := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type,
    ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hb : ∀ b : Fin m, m * s - s ≤ ∑ x : Fin s, ∑ c : Fin (m * s),
      (if Kaff p (f (finProdFinEquiv (b, x))) j (g c) then 1 else 0) := by
    intro b
    let u : Fin s → ZMod p × ZMod p := fun x => eqv p (f (finProdFinEquiv (b, x)))
    let w : Fin (m * s) → ZMod p × ZMod p := fun c => eqv p (g c)
    have hu : Function.Injective u := fun x y h =>
      congrArg Prod.snd (finProdFinEquiv.injective (hf ((eqv p).injective h)))
    have hw : Function.Injective w := fun x y h => hg ((eqv p).injective h)
    have h1 := edges_ge (aff p) u w hw
    have h2 := miss_lt p u hu hs1 hs
    have h3 : (∑ y : Fin (m * s), ∑ x : Fin s, if aff p (u x) (w y) then 1 else 0) =
        ∑ x : Fin s, ∑ c : Fin (m * s),
          (if Kaff p (f (finProdFinEquiv (b, x))) j (g c) then 1 else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun c _ => if_congr Iff.rfl rfl rfl
    omega
  calc m * (m * s - s) = ∑ _b : Fin m, (m * s - s) := by simp
    _ ≤ _ := sum_le_sum fun b _ => hb b

end E761Aff
