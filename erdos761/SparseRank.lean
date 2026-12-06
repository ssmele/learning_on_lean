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
/-- Union bound: one orientation makes every admissible grid cyclic. -/
lemma exists_good_sparse {n t : ℕ} (adj : Fin n → Fin n → Prop)
    (ok : (Fin t → Fin n) → (Fin t → Fin n) → Prop) (E : ℕ)
    (hE : ∀ f g, ok f g → Function.Injective f → Function.Injective g →
      E ≤ Fintype.card (Pos adj f g))
    (hnum : n ^ t * n ^ t * (2 * t + 1) ^ (2 * t) < 2 ^ E) :
    ∃ o : Fin n × Fin n → Bool, ∀ f g, ok f g → Function.Injective f → Function.Injective g →
      ¬ BadS adj f g o := by
  by_contra H
  push Not at H
  obtain ⟨f0, g0, hok0, hf0, hg0, -⟩ := H (fun _ => true)
  have hEn : E ≤ n * n := by
    refine (hE f0 g0 hok0 hf0 hg0).trans ?_
    calc Fintype.card (Pos adj f0 g0) ≤ Fintype.card (Fin n × Fin n) :=
          Fintype.card_le_of_injective (fun q => (f0 q.1.1, g0 q.1.2)) (by
            intro q q' h
            apply Subtype.ext
            exact Prod.ext (hf0 (congrArg Prod.fst h)) (hg0 (congrArg Prod.snd h)))
      _ = n * n := by simp
  let I := (univ : Finset ((Fin t → Fin n) × (Fin t → Fin n))).filter
    (fun fg => ok fg.1 fg.2 ∧ Function.Injective fg.1 ∧ Function.Injective fg.2)
  have hsub : (univ : Finset (Fin n × Fin n → Bool)) ⊆
      I.biUnion (fun fg => univ.filter (BadS adj fg.1 fg.2)) := by
    intro o _
    obtain ⟨f, g, hok, hf, hg, hb⟩ := H o
    exact mem_biUnion.mpr ⟨(f, g), mem_filter.mpr ⟨mem_univ _, hok, hf, hg⟩,
      mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hB : ∀ fg ∈ I, (univ.filter (BadS adj fg.1 fg.2)).card ≤
      (2 * t + 1) ^ (2 * t) * 2 ^ (n * n - E) := by
    intro fg hfg
    obtain ⟨-, hok, hf, hg⟩ := mem_filter.mp hfg
    rw [← Fintype.card_subtype]
    refine (card_badS adj fg.1 fg.2 hf hg).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left (hE _ _ hok hf hg) _)
  have hI : I.card ≤ n ^ t * n ^ t := by
    calc I.card ≤ (univ : Finset ((Fin t → Fin n) × (Fin t → Fin n))).card := card_filter_le _ _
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

end E761Sparse
