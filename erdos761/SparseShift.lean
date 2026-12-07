import FormalConjectures.ErdosProblems.«761»
import Mathlib

namespace E761Sparse


open Finset

/-- Vertices reachable from `x` by a nonempty path. -/
noncomputable def reach {X : Type} [Fintype X] (R : X → X → Prop) (x : X) : Finset X := by
  classical exact univ.filter fun y => Relation.TransGen R x y

lemma reach_lt {X : Type} [Fintype X] {R : X → X → Prop} (hac : ∀ x, ¬ Relation.TransGen R x x)
    {x y : X} (h : R x y) : (reach R y).card < (reach R x).card := by
  classical
  apply card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · simp only [reach, mem_filter, mem_univ, true_and] at hz ⊢
    exact Relation.TransGen.head h hz
  · have : y ∈ reach R x := by
      simp only [reach, mem_filter, mem_univ, true_and]
      exact Relation.TransGen.single h
    have := hsub this
    simp only [reach, mem_filter, mem_univ, true_and] at this
    exact hac y this

open Classical in
/-- **Counting acyclic orientations.** If the bits `b` are determined by any ranking that every arc
of `R b` decreases, then at most `(|X| + 1) ^ |X|` bit vectors give an acyclic relation. -/
lemma card_acyclic {X P : Type} [Fintype X] [Fintype P] (R : (P → Bool) → X → X → Prop)
    (hdet : ∀ b b' (r : X → ℕ), (∀ x y, R b x y → r y < r x) → (∀ x y, R b' x y → r y < r x) →
      b = b') [Fintype {b : P → Bool // ∀ x, ¬ Relation.TransGen (R b) x x}] :
    Fintype.card {b : P → Bool // ∀ x, ¬ Relation.TransGen (R b) x x} ≤
      (Fintype.card X + 1) ^ Fintype.card X := by
  classical
  let F : {b : P → Bool // ∀ x, ¬ Relation.TransGen (R b) x x} → (X → Fin (Fintype.card X + 1)) :=
    fun b x => ⟨(reach (R b.1) x).card, Nat.lt_succ_of_le (card_le_univ _)⟩
  have hF : Function.Injective F := by
    intro b b' h
    apply Subtype.ext
    have hr : ∀ x, (reach (R b.1) x).card = (reach (R b'.1) x).card := fun x =>
      congrArg Fin.val (congrFun h x)
    refine hdet b.1 b'.1 (fun x => (reach (R b.1) x).card) (fun x y hxy => reach_lt b.2 hxy)
      (fun x y hxy => ?_)
    simp only [hr]
    exact reach_lt b'.2 hxy
  calc _ ≤ Fintype.card (X → Fin (Fintype.card X + 1)) := Fintype.card_le_of_injective F hF
    _ = (Fintype.card X + 1) ^ Fintype.card X := by simp

/-- Grid positions that carry an edge. -/
abbrev Pos {n t : ℕ} (adj : Fin n → Fin n → Prop) (f g : Fin t → Fin n) :=
  {q : Fin t × Fin t // adj (f q.1) (g q.2)}

/-- The arcs of the grid given by bits on its edges: row `a` to column `c` when the bit is true. -/
def arcs {n t : ℕ} {adj : Fin n → Fin n → Prop} {f g : Fin t → Fin n} (b : Pos adj f g → Bool) :
    Fin t ⊕ Fin t → Fin t ⊕ Fin t → Prop
  | Sum.inl a, Sum.inr c => ∃ h : adj (f a) (g c), b ⟨(a, c), h⟩ = true
  | Sum.inr c, Sum.inl a => ∃ h : adj (f a) (g c), b ⟨(a, c), h⟩ = false
  | _, _ => False

lemma arcs_det {n t : ℕ} {adj : Fin n → Fin n → Prop} {f g : Fin t → Fin n}
    (b b' : Pos adj f g → Bool) (r : Fin t ⊕ Fin t → ℕ)
    (hb : ∀ x y, arcs b x y → r y < r x) (hb' : ∀ x y, arcs b' x y → r y < r x) : b = b' := by
  funext ⟨⟨a, c⟩, h⟩
  cases hq : b ⟨(a, c), h⟩ <;> cases hq' : b' ⟨(a, c), h⟩
  · rfl
  · have h1 := hb (Sum.inr c) (Sum.inl a) ⟨h, hq⟩
    have h2 := hb' (Sum.inl a) (Sum.inr c) ⟨h, hq'⟩
    omega
  · have h1 := hb (Sum.inl a) (Sum.inr c) ⟨h, hq⟩
    have h2 := hb' (Sum.inr c) (Sum.inl a) ⟨h, hq'⟩
    omega
  · rfl

/-- Global bits `o` whose restriction to the grid `f × g` is acyclic. -/
def BadS {n t : ℕ} (adj : Fin n → Fin n → Prop) (f g : Fin t → Fin n) (o : Fin n × Fin n → Bool) :
    Prop :=
  ∀ x, ¬ Relation.TransGen (arcs (fun q : Pos adj f g => o (f q.1.1, g q.1.2))) x x

open Classical in
lemma card_badS {n t : ℕ} (adj : Fin n → Fin n → Prop) (f g : Fin t → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Fintype.card {o : Fin n × Fin n → Bool // BadS adj f g o} ≤
      (2 * t + 1) ^ (2 * t) * 2 ^ (n * n - Fintype.card (Pos adj f g)) := by
  let e : Pos adj f g → Fin n × Fin n := fun q => (f q.1.1, g q.1.2)
  have he : Function.Injective e := by
    intro q q' h
    apply Subtype.ext
    exact Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))
  let F : {o : Fin n × Fin n → Bool // BadS adj f g o} →
      {b : Pos adj f g → Bool // ∀ x, ¬ Relation.TransGen (arcs b) x x} ×
        ({z : Fin n × Fin n // z ∉ Set.range e} → Bool) :=
    fun o => (⟨fun q => o.1 (e q), o.2⟩, fun z => o.1 z.1)
  have hF : Function.Injective F := by
    intro o o' hoo
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ Set.range e
    · obtain ⟨q, rfl⟩ := hz
      exact congrFun (congrArg (fun w => w.1.1) hoo) q
    · exact congrFun (congrArg (fun w => w.2) hoo) ⟨z, hz⟩
  have hc : Fintype.card {z : Fin n × Fin n // z ∉ Set.range e} =
      n * n - Fintype.card (Pos adj f g) := by
    rw [Fintype.card_subtype_compl]
    have hr : Fintype.card {x // x ∈ Set.range e} = Fintype.card (Pos adj f g) :=
      (Fintype.card_congr (Equiv.ofInjective e he)).symm
    rw [hr]
    simp
  have hA := card_acyclic (X := Fin t ⊕ Fin t) (P := Pos adj f g) (fun b => arcs b)
    (fun b b' r h h' => arcs_det b b' r h h')
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hA
  have h1 := Fintype.card_le_of_injective F hF
  rw [Fintype.card_prod, Fintype.card_fun, hc, Fintype.card_bool] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hA)

open Classical in
/-- Union bound over the middle vertex `j` and the grids `f × g`. -/
lemma exists_good_sparse {n t : ℕ} (adj : Fin n → Fin n → Fin n → Prop)
    (ok : Fin n → (Fin t → Fin n) → (Fin t → Fin n) → Prop) (E : ℕ)
    (hE : ∀ j f g, ok j f g → Function.Injective f → Function.Injective g →
      E ≤ Fintype.card (Pos (adj j) f g))
    (hnum : n * (n ^ t * n ^ t * (2 * t + 1) ^ (2 * t)) < 2 ^ E) :
    ∃ o : Fin n × Fin n → Bool, ∀ j f g, ok j f g → Function.Injective f →
      Function.Injective g → ¬ BadS (adj j) f g o := by
  by_contra H
  push Not at H
  obtain ⟨j0, f0, g0, hok0, hf0, hg0, -⟩ := H (fun _ => true)
  have hEn : E ≤ n * n := by
    refine (hE j0 f0 g0 hok0 hf0 hg0).trans ?_
    calc Fintype.card (Pos (adj j0) f0 g0) ≤ Fintype.card (Fin n × Fin n) :=
          Fintype.card_le_of_injective (fun q => (f0 q.1.1, g0 q.1.2)) (by
            intro q q' h
            apply Subtype.ext
            exact Prod.ext (hf0 (congrArg Prod.fst h)) (hg0 (congrArg Prod.snd h)))
      _ = n * n := by simp
  let I := (univ : Finset (Fin n × ((Fin t → Fin n) × (Fin t → Fin n)))).filter
    (fun w => ok w.1 w.2.1 w.2.2 ∧ Function.Injective w.2.1 ∧ Function.Injective w.2.2)
  have hsub : (univ : Finset (Fin n × Fin n → Bool)) ⊆
      I.biUnion (fun w => univ.filter (BadS (adj w.1) w.2.1 w.2.2)) := by
    intro o _
    obtain ⟨j, f, g, hok, hf, hg, hb⟩ := H o
    exact mem_biUnion.mpr ⟨(j, f, g), mem_filter.mpr ⟨mem_univ _, hok, hf, hg⟩,
      mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hB : ∀ w ∈ I, (univ.filter (BadS (adj w.1) w.2.1 w.2.2)).card ≤
      (2 * t + 1) ^ (2 * t) * 2 ^ (n * n - E) := by
    intro w hw
    obtain ⟨-, hok, hf, hg⟩ := mem_filter.mp hw
    rw [← Fintype.card_subtype]
    refine (card_badS (adj w.1) w.2.1 w.2.2 hf hg).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left (hE _ _ _ hok hf hg) _)
  have hI : I.card ≤ n * (n ^ t * n ^ t) := by
    calc I.card ≤ (univ : Finset (Fin n × ((Fin t → Fin n) × (Fin t → Fin n)))).card :=
          card_filter_le _ _
      _ = _ := by simp
  have h2 : 2 ^ (n * n) = 2 ^ (n * n - E) * 2 ^ E := by
    rw [← pow_add, Nat.sub_add_cancel hEn]
  have hcard := card_le_card hsub
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  have := hcard.trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hB))
  rw [smul_eq_mul, h2] at this
  have hpos : 0 < 2 ^ (n * n - E) := by positivity
  have := this.trans (Nat.mul_le_mul_right _ hI)
  nlinarith

/-- Colours that are frequent among the pairs entering `j`. -/
def inL {n k : ℕ} (t : ℕ) (col : Fin n × Fin n → Fin k) (j : Fin n) : Finset (Fin k) :=
  univ.filter fun α => t ≤ (univ.filter fun i => i < j ∧ col (i, j) = α).card

/-- Colours that are frequent among the pairs leaving `j`. -/
def outL {n k : ℕ} (t : ℕ) (col : Fin n × Fin n → Fin k) (j : Fin n) : Finset (Fin k) :=
  univ.filter fun α => t ≤ (univ.filter fun l => j < l ∧ col (j, l) = α).card

/-- Few pairs leave `i` with a colour that is not frequent there. -/
lemma out_exc {n k : ℕ} (t : ℕ) (col : Fin n × Fin n → Fin k) (i : Fin n) :
    (univ.filter fun l => i < l ∧ col (i, l) ∉ outL t col i).card ≤ k * t := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun l => col (i, l)) (t := univ.filter (· ∉ outL t col i))
    (fun l hl => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.2⟩)]
  calc _ ≤ ∑ _α ∈ univ.filter (· ∉ outL t col i), t := by
        apply sum_le_sum
        intro α hα
        have hα' : ¬ t ≤ (univ.filter fun l => i < l ∧ col (i, l) = α).card := by
          intro h
          exact (mem_filter.mp hα).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hsub : ((univ.filter fun l => i < l ∧ col (i, l) ∉ outL t col i).filter
            fun l => col (i, l) = α) ⊆ univ.filter fun l => i < l ∧ col (i, l) = α := by
          intro l hl
          simp only [mem_filter, mem_univ, true_and] at hl ⊢
          exact ⟨hl.1.1, hl.2⟩
        exact (card_le_card hsub).trans (by omega)
    _ ≤ ∑ _α : Fin k, t := sum_le_sum_of_subset (subset_univ _)
    _ = k * t := by simp

/-- Few pairs enter `j` with a colour that is not frequent there. -/
lemma in_exc {n k : ℕ} (t : ℕ) (col : Fin n × Fin n → Fin k) (j : Fin n) :
    (univ.filter fun i => i < j ∧ col (i, j) ∉ inL t col j).card ≤ k * t := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun i => col (i, j)) (t := univ.filter (· ∉ inL t col j))
    (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2⟩)]
  calc _ ≤ ∑ _α ∈ univ.filter (· ∉ inL t col j), t := by
        apply sum_le_sum
        intro α hα
        have hα' : ¬ t ≤ (univ.filter fun i => i < j ∧ col (i, j) = α).card := by
          intro h
          exact (mem_filter.mp hα).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hsub : ((univ.filter fun i => i < j ∧ col (i, j) ∉ inL t col j).filter
            fun i => col (i, j) = α) ⊆ univ.filter fun i => i < j ∧ col (i, j) = α := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          exact ⟨hi.1.1, hi.2⟩
        exact (card_le_card hsub).trans (by omega)
    _ ≤ ∑ _α : Fin k, t := sum_le_sum_of_subset (subset_univ _)
    _ = k * t := by simp

/-- The counting core: if no colour is frequent on both sides of any `j`, then `n` is small. -/
lemma count_core {n k t : ℕ} (col : Fin n × Fin n → Fin k)
    (hnb : ∀ j α, α ∈ inL t col j → α ∉ outL t col j) : n ≤ 4 ^ k * (4 * k * t + 1) := by
  classical
  by_contra hn
  push Not at hn
  let τ : Fin n → Finset (Fin k) × Finset (Fin k) := fun j => (inL t col j, outL t col j)
  obtain ⟨τ0, -, hQ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin n))) (t := (univ : Finset (Finset (Fin k) × Finset (Fin k))))
    (f := τ) (n := 4 * k * t + 1) (fun _ _ => mem_univ _)
    (by
      rw [card_univ, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
        Fintype.card_fin, ← mul_pow]
      exact hn)
  set Q := univ.filter fun j => τ j = τ0 with hQdef
  set q := Q.card
  let A := (Q ×ˢ Q).filter fun p => p.1 < p.2
  let Eo := A.filter fun p => col p ∉ outL t col p.1
  let Ei := A.filter fun p => col p ∉ inL t col p.2
  have hτ : ∀ j ∈ Q, τ j = τ0 := fun j hj => (mem_filter.mp hj).2
  have hA : A ⊆ Eo ∪ Ei := by
    intro p hp
    have hp' := mem_filter.mp hp
    have h1 : p.1 ∈ Q := (mem_product.mp hp'.1).1
    have h2 : p.2 ∈ Q := (mem_product.mp hp'.1).2
    have hsame : outL t col p.1 = outL t col p.2 := by
      have := (hτ _ h1).trans (hτ _ h2).symm
      exact congrArg Prod.snd this
    by_cases ho : col p ∈ outL t col p.1
    · refine mem_union_right _ (mem_filter.mpr ⟨hp, fun hi => ?_⟩)
      exact hnb p.2 (col p) hi (hsame ▸ ho)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, ho⟩)
  have hEo : Eo.card ≤ q * (k * t) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Q)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)]
    calc _ ≤ ∑ _i ∈ Q, k * t := by
          apply sum_le_sum
          intro i _
          refine le_trans (card_le_card_of_injOn Prod.snd
            (t := univ.filter fun l => i < l ∧ col (i, l) ∉ outL t col i) ?_ ?_) (out_exc t col i)
          · intro p hp
            simp only [Eo, A, mem_filter, mem_coe] at hp
            obtain ⟨⟨⟨-, hlt⟩, hc⟩, rfl⟩ := hp
            exact mem_filter.mpr ⟨mem_univ _, hlt, hc⟩
          · intro p hp p' hp' h
            simp only [Eo, A, mem_filter, mem_coe] at hp hp'
            exact Prod.ext (hp.2.trans hp'.2.symm) h
      _ = q * (k * t) := by simp [q]
  have hEi : Ei.card ≤ q * (k * t) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Q)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)]
    calc _ ≤ ∑ _j ∈ Q, k * t := by
          apply sum_le_sum
          intro j _
          refine le_trans (card_le_card_of_injOn Prod.fst
            (t := univ.filter fun i => i < j ∧ col (i, j) ∉ inL t col j) ?_ ?_) (in_exc t col j)
          · intro p hp
            simp only [Ei, A, mem_filter, mem_coe] at hp
            obtain ⟨⟨⟨-, hlt⟩, hc⟩, rfl⟩ := hp
            exact mem_filter.mpr ⟨mem_univ _, hlt, hc⟩
          · intro p hp p' hp' h
            simp only [Ei, A, mem_filter, mem_coe] at hp hp'
            exact Prod.ext h (hp.2.trans hp'.2.symm)
      _ = q * (k * t) := by simp [q]
  have hoff : Q.offDiag ⊆ A ∪ A.image Prod.swap := by
    intro p hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, h⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨p.swap, mem_filter.mpr
        ⟨mem_product.mpr ⟨h2, h1⟩, h⟩, by simp⟩)
  have hAc : q * q - q ≤ 2 * A.card := by
    rw [← offDiag_card]
    calc _ ≤ (A ∪ A.image Prod.swap).card := card_le_card hoff
      _ ≤ A.card + (A.image Prod.swap).card := card_union_le _ _
      _ ≤ A.card + A.card := Nat.add_le_add_left card_image_le _
      _ = 2 * A.card := by ring
  have hAE := (card_le_card hA).trans (card_union_le _ _)
  have key : q * q ≤ q * (4 * k * t + 1) := by
    have : q * q - q ≤ q * (4 * k * t) := by nlinarith
    have : q * (4 * k * t + 1) = q * (4 * k * t) + q := by ring
    omega
  have := Nat.le_of_mul_le_mul_left key (by omega)
  omega


/-- A subgraph of the shift graph: at the middle vertex `j`, the edge `(i, j) ~ (j, l)` is kept
exactly when `K i j l`. -/
def sparseShift (n : ℕ) (K : Fin n → Fin n → Fin n → Prop) :
    SimpleGraph {p : Fin n × Fin n // p.1 < p.2} where
  Adj x y := (x.1.2 = y.1.1 ∧ K x.1.1 x.1.2 y.1.2) ∨ (y.1.2 = x.1.1 ∧ K y.1.1 y.1.2 x.1.2)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact x.2.ne h.symm⟩

/-- The orientation given by `o`: a kept edge `(i, j) ~ (j, l)` points to `(j, l)` iff `o (i, l)`. -/
def sori (n : ℕ) (K : Fin n → Fin n → Fin n → Prop) (o : Fin n × Fin n → Bool) :
    Digraph {p : Fin n × Fin n // p.1 < p.2} where
  Adj x y := (x.1.2 = y.1.1 ∧ K x.1.1 x.1.2 y.1.2 ∧ o (x.1.1, y.1.2) = true) ∨
    (y.1.2 = x.1.1 ∧ K y.1.1 y.1.2 x.1.2 ∧ o (y.1.1, x.1.2) = false)

lemma sori_isOrientation (n : ℕ) (K : Fin n → Fin n → Fin n → Prop) (o : Fin n × Fin n → Bool) :
    (sori n K o).IsOrientation (sparseShift n K) := by
  refine ⟨fun x y h => ?_, fun x y hxy => ?_⟩
  · rcases h with ⟨h, hK, -⟩ | ⟨h, hK, -⟩
    · exact Or.inl ⟨h, hK⟩
    · exact Or.inr ⟨h, hK⟩
  · have hx := x.2
    have hy := y.2
    rcases hxy with ⟨h, hK⟩ | ⟨h, hK⟩
    · have hne : y.1.2 ≠ x.1.1 := fun h' => by
        have : x.1.2 < y.1.2 := h ▸ hy
        exact absurd (h' ▸ this) (not_lt.mpr hx.le)
      rw [h] at hK
      simp only [sori, h, hne, hK, true_and, false_and, or_false, Bool.not_eq_true]
      cases o (x.1.1, y.1.2) <;> simp
    · have hne : x.1.2 ≠ y.1.1 := fun h' => by
        have : y.1.2 < x.1.2 := h ▸ hx
        exact absurd (h' ▸ this) (not_lt.mpr hy.le)
      rw [h] at hK
      simp only [sori, h, hne, hK, true_and, false_and, false_or, Bool.not_eq_true]
      cases o (y.1.1, x.1.2) <;> simp

/-- The kept edges at `j` between the in-arcs `f` and the out-arcs `g`. -/
abbrev adjAt {n : ℕ} (K : Fin n → Fin n → Fin n → Prop) (j : Fin n) : Fin n → Fin n → Prop :=
  fun i l => K i j l

/-- A colouring with acyclic classes has no colour that is frequent on both sides of a vertex. -/
lemma no_both_sparse {n k t : ℕ} (K : Fin n → Fin n → Fin n → Prop) (o : Fin n × Fin n → Bool)
    (ho : ∀ j (f g : Fin t → Fin n), ((∀ a, f a < j) ∧ ∀ c, j < g c) → Function.Injective f →
      Function.Injective g → ¬ BadS (adjAt K j) f g o)
    (c : {p : Fin n × Fin n // p.1 < p.2} → Fin k)
    (hc : ∀ i : Fin k, Erdos761.IsAcyclicOn (sori n K o) {v | c v = i}) (α0 : Fin k) :
    ∀ j α, α ∈ inL t (fun p => if hp : p.1 < p.2 then c ⟨p, hp⟩ else α0) j →
      α ∉ outL t (fun p => if hp : p.1 < p.2 then c ⟨p, hp⟩ else α0) j := by
  classical
  intro j α hin hout
  set col : Fin n × Fin n → Fin k := fun p => if hp : p.1 < p.2 then c ⟨p, hp⟩ else α0
  have hS := (mem_filter.mp hin).2
  have hT := (mem_filter.mp hout).2
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hS
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hT
  let f : Fin t → Fin n := fun x => S.orderEmbOfFin hScard x
  let g : Fin t → Fin n := fun x => T.orderEmbOfFin hTcard x
  have hfS : ∀ x, f x < j ∧ col (f x, j) = α := fun x => by
    have := hSsub (S.orderEmbOfFin_mem hScard x)
    simpa using this
  have hgT : ∀ x, j < g x ∧ col (j, g x) = α := fun x => by
    have := hTsub (T.orderEmbOfFin_mem hTcard x)
    simpa using this
  have hbad := ho j f g ⟨fun a => (hfS a).1, fun c => (hgT c).1⟩
    (S.orderEmbOfFin hScard).injective (T.orderEmbOfFin hTcard).injective
  simp only [BadS, not_forall, not_not] at hbad
  obtain ⟨x0, hcyc⟩ := hbad
  have hcol : ∀ a b (hab : a < b), col (a, b) = α → c ⟨(a, b), hab⟩ = α := fun a b hab h => by
    simpa [col, hab] using h
  let φ : Fin t ⊕ Fin t → {p : Fin n × Fin n // p.1 < p.2}
    | Sum.inl a => ⟨(f a, j), (hfS a).1⟩
    | Sum.inr b => ⟨(j, g b), (hgT b).1⟩
  have hφc : ∀ x, c (φ x) = α := by
    rintro (a | b)
    · exact hcol _ _ _ (hfS a).2
    · exact hcol _ _ _ (hgT b).2
  apply hc α (φ x0)
  refine Relation.TransGen.lift φ (fun x y hxy => ⟨hφc x, hφc y, ?_⟩) x0 x0 hcyc
  rcases x with a | b <;> rcases y with a' | b'
  · exact hxy.elim
  · obtain ⟨hK, hb⟩ := hxy
    exact Or.inl ⟨rfl, hK, hb⟩
  · obtain ⟨hK, hb⟩ := hxy
    exact Or.inr ⟨rfl, hK, hb⟩
  · exact hxy.elim

open Classical in
/-- **Theorem B′ (sparse shift graphs).** If at every middle vertex every `t × t` grid of in-arcs
and out-arcs keeps at least `E` edges, and `n · n^{2t} · (2t+1)^{2t} < 2^E`, then a subgraph of the
shift graph on more than `4^k (4kt + 1)` points is not `k`-dicolourable. -/
theorem sparse_not_dicolorable {n k t E : ℕ} (K : Fin n → Fin n → Fin n → Prop)
    (hdense : ∀ j (f g : Fin t → Fin n), (∀ a, f a < j) → (∀ c, j < g c) →
      Function.Injective f → Function.Injective g → E ≤ Fintype.card (Pos (adjAt K j) f g))
    (hnum : n * (n ^ t * n ^ t * (2 * t + 1) ^ (2 * t)) < 2 ^ E)
    (hn : 4 ^ k * (4 * k * t + 1) < n) :
    ¬ Erdos761.Dicolorable (sparseShift n K) k := by
  intro hdc
  obtain ⟨o, ho⟩ := exists_good_sparse (adjAt K)
    (fun j f g => (∀ a, f a < j) ∧ ∀ c, j < g c) E
    (fun j f g hok hf hg => hdense j f g hok.1 hok.2 hf hg) hnum
  obtain ⟨c, hc⟩ := hdc _ (sori_isOrientation n K o)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have h1 : 1 < n := by simpa using hn
    exact (c ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩).elim0
  have hcore := count_core _ (no_both_sparse K o ho c hc ⟨0, hk⟩)
  omega

/-- The counting core with types given by the frequent out-colours alone. -/
lemma count_core2 {n k t : ℕ} (col : Fin n × Fin n → Fin k)
    (hnb : ∀ j α, α ∈ inL t col j → α ∉ outL t col j) : n ≤ 2 ^ k * (4 * k * t + 1) := by
  classical
  by_contra hn
  push Not at hn
  let τ : Fin n → Finset (Fin k) := fun j => outL t col j
  obtain ⟨τ0, -, hQ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin n))) (t := (univ : Finset (Finset (Fin k))))
    (f := τ) (n := 4 * k * t + 1) (fun _ _ => mem_univ _)
    (by
      rw [card_univ, card_univ, Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
      exact hn)
  set Q := univ.filter fun j => τ j = τ0 with hQdef
  set q := Q.card
  let A := (Q ×ˢ Q).filter fun p => p.1 < p.2
  let Eo := A.filter fun p => col p ∉ outL t col p.1
  let Ei := A.filter fun p => col p ∉ inL t col p.2
  have hτ : ∀ j ∈ Q, τ j = τ0 := fun j hj => (mem_filter.mp hj).2
  have hA : A ⊆ Eo ∪ Ei := by
    intro p hp
    have hp' := mem_filter.mp hp
    have h1 : p.1 ∈ Q := (mem_product.mp hp'.1).1
    have h2 : p.2 ∈ Q := (mem_product.mp hp'.1).2
    have hsame : outL t col p.1 = outL t col p.2 := (hτ _ h1).trans (hτ _ h2).symm
    by_cases ho : col p ∈ outL t col p.1
    · refine mem_union_right _ (mem_filter.mpr ⟨hp, fun hi => ?_⟩)
      exact hnb p.2 (col p) hi (hsame ▸ ho)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, ho⟩)
  have hEo : Eo.card ≤ q * (k * t) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Q)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)]
    calc _ ≤ ∑ _i ∈ Q, k * t := by
          apply sum_le_sum
          intro i _
          refine le_trans (card_le_card_of_injOn Prod.snd
            (t := univ.filter fun l => i < l ∧ col (i, l) ∉ outL t col i) ?_ ?_) (out_exc t col i)
          · intro p hp
            simp only [Eo, A, mem_filter, mem_coe] at hp
            obtain ⟨⟨⟨-, hlt⟩, hc⟩, rfl⟩ := hp
            exact mem_filter.mpr ⟨mem_univ _, hlt, hc⟩
          · intro p hp p' hp' h
            simp only [Eo, A, mem_filter, mem_coe] at hp hp'
            exact Prod.ext (hp.2.trans hp'.2.symm) h
      _ = q * (k * t) := by simp [q]
  have hEi : Ei.card ≤ q * (k * t) := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Q)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)]
    calc _ ≤ ∑ _j ∈ Q, k * t := by
          apply sum_le_sum
          intro j _
          refine le_trans (card_le_card_of_injOn Prod.fst
            (t := univ.filter fun i => i < j ∧ col (i, j) ∉ inL t col j) ?_ ?_) (in_exc t col j)
          · intro p hp
            simp only [Ei, A, mem_filter, mem_coe] at hp
            obtain ⟨⟨⟨-, hlt⟩, hc⟩, rfl⟩ := hp
            exact mem_filter.mpr ⟨mem_univ _, hlt, hc⟩
          · intro p hp p' hp' h
            simp only [Ei, A, mem_filter, mem_coe] at hp hp'
            exact Prod.ext h (hp.2.trans hp'.2.symm)
      _ = q * (k * t) := by simp [q]
  have hoff : Q.offDiag ⊆ A ∪ A.image Prod.swap := by
    intro p hp
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hp
    rcases lt_or_gt_of_ne hne with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, h⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨p.swap, mem_filter.mpr
        ⟨mem_product.mpr ⟨h2, h1⟩, h⟩, by simp⟩)
  have hAc : q * q - q ≤ 2 * A.card := by
    rw [← offDiag_card]
    calc _ ≤ (A ∪ A.image Prod.swap).card := card_le_card hoff
      _ ≤ A.card + (A.image Prod.swap).card := card_union_le _ _
      _ ≤ A.card + A.card := Nat.add_le_add_left card_image_le _
      _ = 2 * A.card := by ring
  have hAE := (card_le_card hA).trans (card_union_le _ _)
  have key : q * q ≤ q * (4 * k * t + 1) := by
    have : q * q - q ≤ q * (4 * k * t) := by nlinarith
    have : q * (4 * k * t + 1) = q * (4 * k * t) + q := by ring
    omega
  have := Nat.le_of_mul_le_mul_left key (by omega)
  omega

open Classical in
/-- The sparse criterion with the sharper count `2 ^ k (4kt + 1) < n`. -/
theorem sparse_not_dicolorable2 {n k t E : ℕ} (K : Fin n → Fin n → Fin n → Prop)
    (hdense : ∀ j (f g : Fin t → Fin n), (∀ a, f a < j) → (∀ c, j < g c) →
      Function.Injective f → Function.Injective g → E ≤ Fintype.card (Pos (adjAt K j) f g))
    (hnum : n * (n ^ t * n ^ t * (2 * t + 1) ^ (2 * t)) < 2 ^ E)
    (hn : 2 ^ k * (4 * k * t + 1) < n) :
    ¬ Erdos761.Dicolorable (sparseShift n K) k := by
  intro hdc
  obtain ⟨o, ho⟩ := exists_good_sparse (adjAt K)
    (fun j f g => (∀ a, f a < j) ∧ ∀ c, j < g c) E
    (fun j f g hok hf hg => hdense j f g hok.1 hok.2 hf hg) hnum
  obtain ⟨c, hc⟩ := hdc _ (sori_isOrientation n K o)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have h1 : 1 < n := by simpa using hn
    exact (c ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩).elim0
  have hcore := count_core2 _ (no_both_sparse K o ho c hc ⟨0, hk⟩)
  omega

/-- More colours never hurt. -/
lemma dicolorable_mono {V : Type*} {G : SimpleGraph V} {j k : ℕ} (hjk : j ≤ k)
    (h : Erdos761.Dicolorable G j) : Erdos761.Dicolorable G k := by
  intro D hD
  obtain ⟨c, hc⟩ := h D hD
  refine ⟨fun v => Fin.castLE hjk (c v), fun i v hv => ?_⟩
  by_cases hi : ∃ i' : Fin j, Fin.castLE hjk i' = i
  · obtain ⟨i', rfl⟩ := hi
    apply hc i' v
    refine Relation.TransGen.lift id (fun a b hab => ?_) v v hv
    exact ⟨Fin.castLE_injective hjk hab.1, Fin.castLE_injective hjk hab.2.1, hab.2.2⟩
  · have hv' := hv
    cases hv' with
    | single hab => exact hi ⟨c v, hab.1⟩
    | tail _ hab => exact hi ⟨c v, hab.2.1⟩


lemma sq_lt_two_pow (L : ℕ) (hL : 5 ≤ L) : L * L < 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ]
    nlinarith

lemma num_full (L : ℕ) (hL : 3 ≤ L) :
    2 ^ L * ((2 ^ L) ^ (8 * L) * (2 ^ L) ^ (8 * L) * (2 * (8 * L) + 1) ^ (2 * (8 * L))) <
      2 ^ (8 * L * (8 * L)) := by
  have h0 : L < 2 ^ L := Nat.lt_two_pow_self
  have h1 : 2 * (8 * L) + 1 ≤ 2 ^ (L + 5) := by
    rw [pow_add]
    norm_num
    omega
  have h2 : (2 * (8 * L) + 1) ^ (2 * (8 * L)) ≤ (2 ^ (L + 5)) ^ (2 * (8 * L)) :=
    Nat.pow_le_pow_left h1 _
  calc _ ≤ 2 ^ L * ((2 ^ L) ^ (8 * L) * (2 ^ L) ^ (8 * L) * (2 ^ (L + 5)) ^ (2 * (8 * L))) := by
        gcongr
    _ = 2 ^ (L + (L * (8 * L) + L * (8 * L) + (L + 5) * (2 * (8 * L)))) := by
        simp only [← pow_mul, ← pow_add]
    _ < 2 ^ (8 * L * (8 * L)) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

open Classical in
/-- Sanity check: keeping every edge, Theorem B′ recovers the full shift-graph theorem. -/
theorem full_not_dicolorable (k : ℕ) :
    ∃ n, ¬ Erdos761.Dicolorable (sparseShift n (fun _ _ _ => True)) k := by
  set L := 4 ^ k * (32 * k + 1) + 5 with hLdef
  have hL5 : 5 ≤ L := by omega
  refine ⟨2 ^ L, sparse_not_dicolorable (t := 8 * L) (E := 8 * L * (8 * L)) _ ?_
    (num_full L (by omega)) ?_⟩
  · intro j f g _ _ _ _
    simp [Pos, adjAt]
  · have hA : 4 ^ k * (4 * k * (8 * L) + 1) ≤ 4 ^ k * (32 * k + 1) * L := by
      have : 4 * k * (8 * L) + 1 ≤ (32 * k + 1) * L := by nlinarith
      calc _ ≤ 4 ^ k * ((32 * k + 1) * L) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    have hB : 4 ^ k * (32 * k + 1) * L < L * L :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have := sq_lt_two_pow L hL5
    omega



open Finset

section Incidence

variable {R C : Type} [Fintype C] [DecidableEq C]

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

end Incidence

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


lemma vert_ne {n : ℕ} {x y : {p : Fin n × Fin n // p.1 < p.2}} (h : x ≠ y) :
    x.1.1.val ≠ y.1.1.val ∨ x.1.2.val ≠ y.1.2.val := by
  by_contra hc
  push Not at hc
  exact h (Subtype.ext (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2)))

/-- If no two rows share two columns (ignoring the middle vertex), the sparse shift graph has no
4-cycle: every 4-cycle of a shift graph lies inside one piece `In(j) × Out(j)`. -/
theorem sparseShift_noC4 {n : ℕ} (K : Fin n → Fin n → Fin n → Prop)
    (hK : ∀ i i' l l' j1 j2 j3 j4, i ≠ i' → l ≠ l' → K i j1 l → K i j2 l' → K i' j3 l →
      K i' j4 l' → False)
    (x1 x2 y1 y2 : {p : Fin n × Fin n // p.1 < p.2}) (hx : x1 ≠ x2) (hy : y1 ≠ y2)
    (h11 : (sparseShift n K).Adj x1 y1) (h12 : (sparseShift n K).Adj x1 y2)
    (h21 : (sparseShift n K).Adj x2 y1) (h22 : (sparseShift n K).Adj x2 y2) : False := by
  have o1 := x1.2
  have o2 := x2.2
  have o3 := y1.2
  have o4 := y2.2
  rw [Fin.lt_def] at o1 o2 o3 o4
  have nx := vert_ne hx
  have ny := vert_ne hy
  rcases h11 with ⟨e11, k11⟩ | ⟨e11, k11⟩ <;> rcases h12 with ⟨e12, k12⟩ | ⟨e12, k12⟩ <;>
    rcases h21 with ⟨e21, k21⟩ | ⟨e21, k21⟩ <;> rcases h22 with ⟨e22, k22⟩ | ⟨e22, k22⟩ <;>
    rw [Fin.ext_iff] at e11 e12 e21 e22 <;>
    first
    | omega
    | exact hK _ _ _ _ _ _ _ _ (fun h => by rw [Fin.ext_iff] at h; omega)
        (fun h => by rw [Fin.ext_iff] at h; omega) k11 k12 k21 k22
    | exact hK _ _ _ _ _ _ _ _ (fun h => by rw [Fin.ext_iff] at h; omega)
        (fun h => by rw [Fin.ext_iff] at h; omega) k11 k21 k12 k22

lemma Kaff_noC4 (p : ℕ) [Fact p.Prime] : ∀ i i' l l' j1 j2 j3 j4 : Fin (p * p), i ≠ i' → l ≠ l' →
    Kaff p i j1 l → Kaff p i j2 l' → Kaff p i' j3 l → Kaff p i' j4 l' → False := by
  intro i i' l l' _ _ _ _ hi hl h1 h2 h3 h4
  have hr : eqv p i ≠ eqv p i' := fun h => hi ((eqv p).injective h)
  have := card_le_one.mp (aff_co p _ _ hr) (eqv p l) (mem_filter.mpr ⟨mem_univ _, h1, h3⟩)
    (eqv p l') (mem_filter.mpr ⟨mem_univ _, h2, h4⟩)
  exact hl ((eqv p).injective this)

lemma arith_hs (p X : ℕ) (hhi : p ≤ 2 * (X * X)) : p ^ 3 ≤ (p * (2 * X)) ^ 2 := by
  have : p ^ 3 = p ^ 2 * p := by ring
  rw [this]
  nlinarith

lemma arith_aux (F k t : ℕ) (ht : 1 ≤ t) : F * (4 * k * t + 1) ≤ F * (4 * k + 1) * t := by
  nlinarith

lemma arith_hn (k a X p : ℕ) (hQ : 2 * (4 ^ k * (4 * k + 1)) * (16 * a + 14) ≤ X)
    (hlo : X * X < p) :
    4 ^ k * (4 * k * ((16 * a + 14) * (p * (2 * X))) + 1) < p * p := by
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; omega
    · nlinarith
  have hX : 1 ≤ X := by
    by_contra h
    have : X = 0 := by omega
    subst this
    have : 1 ≤ 2 * (4 ^ k * (4 * k + 1)) * (16 * a + 14) :=
      Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
    omega
  have ht : 1 ≤ (16 * a + 14) * (p * (2 * X)) :=
    Nat.mul_pos (by omega) (Nat.mul_pos hp (by omega))
  have e1 := arith_aux (4 ^ k) k _ ht
  have e2 : 4 ^ k * (4 * k + 1) * ((16 * a + 14) * (p * (2 * X))) =
      (2 * (4 ^ k * (4 * k + 1)) * (16 * a + 14)) * X * p := by ring
  have e3 : (2 * (4 ^ k * (4 * k + 1)) * (16 * a + 14)) * X * p ≤ X * X * p :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ)
  have e4 : X * X * p < p * p := Nat.mul_lt_mul_of_pos_right hlo (by omega)
  omega

lemma exp_ineq (a t : ℕ) (h : 4 * a + 3 ≤ t) :
    4 * a + 2 + ((4 * a + 2) * t + (4 * a + 2) * t + (4 * a + 4) * (2 * t)) < (16 * a + 13) * t := by
  nlinarith

lemma arith_hnum (a X p : ℕ) (hXd : X = 2 ^ a) (hhi : p ≤ 2 * (X * X)) (hmX : 16 * a + 14 ≤ X)
    (hp : 1 ≤ p) :
    p * p * ((p * p) ^ ((16 * a + 14) * (p * (2 * X))) * (p * p) ^ ((16 * a + 14) * (p * (2 * X))) *
      (2 * ((16 * a + 14) * (p * (2 * X))) + 1) ^ (2 * ((16 * a + 14) * (p * (2 * X))))) <
      2 ^ ((16 * a + 14) * ((16 * a + 14) * (p * (2 * X)) - p * (2 * X))) := by
  have hX1 : 1 ≤ X := by omega
  have hB : 2 ^ (4 * a + 2) = 4 * (X * X * (X * X)) := by
    rw [hXd, pow_add, pow_mul']; ring
  have hB' : 2 ^ (4 * a + 4) = 16 * (X * X * (X * X)) := by
    rw [hXd, pow_add, pow_mul']; ring
  have hpp : p * p ≤ 2 ^ (4 * a + 2) := by rw [hB]; nlinarith
  have htB : (16 * a + 14) * (p * (2 * X)) ≤ 2 ^ (4 * a + 2) := by
    rw [hB]
    have : (16 * a + 14) * (p * (2 * X)) ≤ X * (2 * (X * X) * (2 * X)) :=
      Nat.mul_le_mul hmX (Nat.mul_le_mul_right _ hhi)
    nlinarith
  have hE : (16 * a + 14) * ((16 * a + 14) * (p * (2 * X)) - p * (2 * X)) =
      (16 * a + 13) * ((16 * a + 14) * (p * (2 * X))) := by
    have : (16 * a + 14) * (p * (2 * X)) - p * (2 * X) = (16 * a + 13) * (p * (2 * X)) := by
      apply Nat.sub_eq_of_eq_add
      ring
    rw [this]; ring
  have ht3 : 4 * a + 3 ≤ (16 * a + 14) * (p * (2 * X)) := by
    have : 1 ≤ p * (2 * X) := Nat.mul_pos hp (by omega)
    nlinarith
  rw [hE]
  generalize (16 * a + 14) * (p * (2 * X)) = t at *
  have h2t : 2 * t + 1 ≤ 2 ^ (4 * a + 4) := by
    rw [hB] at htB
    rw [hB']
    have : 1 ≤ X * X * (X * X) := Nat.mul_pos (Nat.mul_pos hX1 hX1) (Nat.mul_pos hX1 hX1)
    omega
  calc _ ≤ 2 ^ (4 * a + 2) * ((2 ^ (4 * a + 2)) ^ t * (2 ^ (4 * a + 2)) ^ t *
        (2 ^ (4 * a + 4)) ^ (2 * t)) := by gcongr
    _ = 2 ^ (4 * a + 2 + ((4 * a + 2) * t + (4 * a + 2) * t + (4 * a + 4) * (2 * t))) := by
        simp only [← pow_mul, ← pow_add]
    _ < 2 ^ ((16 * a + 13) * t) := Nat.pow_lt_pow_right (by norm_num) (exp_ineq a t ht3)

/-- **Explicit sparse example.** For every `k` there is a subgraph of a shift graph with no 4-cycle
(so no `K_{2,2}`, let alone fat bicliques) that is not `k`-dicolourable. The rule: points
`Fin (p * p) ≃ 𝔽_p²`, keep `(i, j) ~ (j, l)` iff `i = (a, b)` lies on the line `l = (c, e)`,
i.e. `b + e = a c`. -/
theorem affine_not_dicolorable (k : ℕ) :
    ∃ (n : ℕ) (K : Fin n → Fin n → Fin n → Prop),
      (∀ x1 x2 y1 y2, x1 ≠ x2 → y1 ≠ y2 → (sparseShift n K).Adj x1 y1 →
        (sparseShift n K).Adj x1 y2 → (sparseShift n K).Adj x2 y1 →
        (sparseShift n K).Adj x2 y2 → False) ∧
      ¬ Erdos761.Dicolorable (sparseShift n K) k := by
  obtain ⟨a, ha⟩ : ∃ a, a = 60 * (4 ^ k * (4 * k + 1)) + 5 := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = 2 ^ a := ⟨_, rfl⟩
  have hQ1 : 1 ≤ 4 ^ k * (4 * k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX : a * a < X := hXd ▸ sq_lt_two_pow a (by omega)
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4 ^ a) (by positivity)
  have := Fact.mk hp
  have h4 : 4 ^ a = X * X := by rw [hXd, ← mul_pow]; norm_num
  rw [h4] at hlo hhi
  have hQ : 2 * (4 ^ k * (4 * k + 1)) * (16 * a + 14) ≤ X := by
    have : 2 * (4 ^ k * (4 * k + 1)) * (16 * a + 14) ≤ 60 * (4 ^ k * (4 * k + 1)) * a := by
      nlinarith
    nlinarith
  have hmX : 16 * a + 14 ≤ X := by nlinarith
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hs1 : 1 ≤ p * (2 * X) := Nat.mul_pos hp1 (by omega)
  refine ⟨p * p, Kaff p, fun x1 x2 y1 y2 => sparseShift_noC4 _ (Kaff_noC4 p) x1 x2 y1 y2, ?_⟩
  exact sparse_not_dicolorable (Kaff p) (t := (16 * a + 14) * (p * (2 * X)))
    (E := (16 * a + 14) * ((16 * a + 14) * (p * (2 * X)) - p * (2 * X)))
    (fun j f g _ _ hf hg => aff_dense p hs1 (arith_hs p X hhi) j f g hf hg)
    (arith_hnum a X p hXd hhi hmX hp1) (arith_hn k a X p hQ hlo)

/-- **Explicit 4-cycle-free subgraphs of shift graphs with unbounded dichromatic number.** -/
theorem affine_dichromatic (k : ℕ) :
    ∃ (n : ℕ) (K : Fin n → Fin n → Fin n → Prop),
      (∀ x1 x2 y1 y2, x1 ≠ x2 → y1 ≠ y2 → (sparseShift n K).Adj x1 y1 →
        (sparseShift n K).Adj x1 y2 → (sparseShift n K).Adj x2 y1 →
        (sparseShift n K).Adj x2 y2 → False) ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ Erdos761.dichromaticNumber (sparseShift n K) := by
  obtain ⟨n, K, hC4, hn⟩ := affine_not_dicolorable k
  refine ⟨n, K, hC4, le_iInf₂ fun j hj => ?_⟩
  have : k + 1 ≤ j := by
    by_contra hlt
    exact hn (dicolorable_mono (by omega) hj)
  exact_mod_cast this

end E761Sparse
