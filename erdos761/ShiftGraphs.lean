import FormalConjectures.ErdosProblems.«761»
import Mathlib

namespace E761Shift

open Finset

/-- The directed 4-cycle pattern on a 2 × 2 block. -/
def Pat (B : Fin 2 × Fin 2 → Bool) : Prop :=
  (B (0, 0) && !B (1, 0) && B (1, 1) && !B (0, 1)) = true

instance : DecidablePred Pat := fun B => by unfold Pat; infer_instance

lemma card_noPat : Fintype.card {B : Fin 2 × Fin 2 → Bool // ¬ Pat B} = 15 := by
  decide

/-- The block `(p, q)` of a `2h × 2h` matrix. -/
def blk (h : ℕ) (M : Fin (h * 2) × Fin (h * 2) → Bool) (p q : Fin h) : Fin 2 × Fin 2 → Bool :=
  fun b => M (finProdFinEquiv (p, b.1), finProdFinEquiv (q, b.2))

lemma card_R (h : ℕ) :
    Fintype.card {M : Fin (h * 2) × Fin (h * 2) → Bool // ∀ p q, ¬ Pat (blk h M p q)} ≤
      15 ^ (h * h) := by
  let F : {M : Fin (h * 2) × Fin (h * 2) → Bool // ∀ p q, ¬ Pat (blk h M p q)} →
      (Fin h × Fin h → {B : Fin 2 × Fin 2 → Bool // ¬ Pat B}) :=
    fun M pq => ⟨blk h M.1 pq.1 pq.2, M.2 _ _⟩
  have hF : Function.Injective F := by
    intro M M' hMM
    apply Subtype.ext
    funext ⟨x, y⟩
    obtain ⟨⟨p, b1⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨q, b2⟩, rfl⟩ := finProdFinEquiv.surjective y
    have := congrArg (fun f => (f (p, q)).1 (b1, b2)) hMM
    simpa [F, blk] using this
  calc _ ≤ Fintype.card (Fin h × Fin h → {B : Fin 2 × Fin 2 → Bool // ¬ Pat B}) :=
        Fintype.card_le_of_injective F hF
    _ = 15 ^ (h * h) := by rw [Fintype.card_fun, card_noPat]; simp

/-- The orientations that avoid the pattern on every block of the grid `f × g`. -/
def Bad {n : ℕ} (h : ℕ) (f g : Fin (h * 2) → Fin n) (o : Fin n × Fin n → Bool) : Prop :=
  ∀ p q, ¬ Pat (blk h (fun x => o (f x.1, g x.2)) p q)

open Classical in
lemma card_bad {n h : ℕ} (f g : Fin (h * 2) → Fin n) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    Fintype.card {o : Fin n × Fin n → Bool // Bad h f g o} ≤
      15 ^ (h * h) * 2 ^ (n * n - (h * 2) * (h * 2)) := by
  classical
  let e : Fin (h * 2) × Fin (h * 2) → Fin n × Fin n := Prod.map f g
  have he : Function.Injective e := hf.prodMap hg
  let F : {o : Fin n × Fin n → Bool // Bad h f g o} →
      {M : Fin (h * 2) × Fin (h * 2) → Bool // ∀ p q, ¬ Pat (blk h M p q)} ×
        ({z : Fin n × Fin n // z ∉ Set.range e} → Bool) :=
    fun o => (⟨fun x => o.1 (f x.1, g x.2), o.2⟩, fun z => o.1 z.1)
  have hF : Function.Injective F := by
    intro o o' hoo
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hz
      have := congrArg (fun w => w.1.1 x) hoo
      simpa [F, e, Prod.map] using this
    · have := congrArg (fun w => w.2 ⟨z, hz⟩) hoo
      simpa [F] using this
  have hc : Fintype.card {z : Fin n × Fin n // z ∉ Set.range e} =
      n * n - (h * 2) * (h * 2) := by
    rw [Fintype.card_subtype_compl]
    have hr : Fintype.card {x // x ∈ Set.range e} = Fintype.card (Fin (h * 2) × Fin (h * 2)) :=
      (Fintype.card_congr (Equiv.ofInjective e he)).symm
    rw [hr]
    simp
  calc _ ≤ _ := Fintype.card_le_of_injective F hF
    _ = Fintype.card {M : Fin (h * 2) × Fin (h * 2) → Bool // ∀ p q, ¬ Pat (blk h M p q)} *
          2 ^ (n * n - (h * 2) * (h * 2)) := by
      rw [Fintype.card_prod, Fintype.card_fun, hc, Fintype.card_bool]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_R h)

open Classical in
/-- Union bound: some orientation is not bad on any injective grid. -/
lemma exists_good (n h : ℕ) (hnum : n ^ (h * 2) * n ^ (h * 2) * 15 ^ (h * h) < 16 ^ (h * h)) :
    ∃ o : Fin n × Fin n → Bool, ∀ f g : Fin (h * 2) → Fin n, Function.Injective f →
      Function.Injective g → ¬ Bad h f g o := by
  by_contra H
  push Not at H
  have htn : h * 2 ≤ n := by
    obtain ⟨f, -, hf, -, -⟩ := H (fun _ => true)
    simpa using Fintype.card_le_of_injective f hf
  let I := (univ : Finset ((Fin (h * 2) → Fin n) × (Fin (h * 2) → Fin n))).filter
    (fun fg => Function.Injective fg.1 ∧ Function.Injective fg.2)
  have hsub : (univ : Finset (Fin n × Fin n → Bool)) ⊆
      I.biUnion (fun fg => univ.filter (Bad h fg.1 fg.2)) := by
    intro o _
    obtain ⟨f, g, hf, hg, hb⟩ := H o
    exact mem_biUnion.mpr ⟨(f, g), mem_filter.mpr ⟨mem_univ _, hf, hg⟩,
      mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hB : ∀ fg ∈ I, (univ.filter (Bad h fg.1 fg.2)).card ≤
      15 ^ (h * h) * 2 ^ (n * n - (h * 2) * (h * 2)) := by
    intro fg hfg
    obtain ⟨-, hf, hg⟩ := mem_filter.mp hfg
    rw [← Fintype.card_subtype]
    exact card_bad fg.1 fg.2 hf hg
  have hI : I.card ≤ n ^ (h * 2) * n ^ (h * 2) := by
    calc I.card ≤ (univ : Finset ((Fin (h * 2) → Fin n) × (Fin (h * 2) → Fin n))).card :=
          card_filter_le _ _
      _ = _ := by simp
  have h2 : 2 ^ (n * n) = 2 ^ (n * n - (h * 2) * (h * 2)) * 16 ^ (h * h) := by
    have hle : (h * 2) * (h * 2) ≤ n * n := Nat.mul_le_mul htn htn
    rw [show (16 : ℕ) ^ (h * h) = 2 ^ ((h * 2) * (h * 2)) by
      rw [show (h * 2) * (h * 2) = 4 * (h * h) by ring, pow_mul (2 : ℕ) 4]; norm_num, ← pow_add,
      Nat.sub_add_cancel hle]
  have hcard := card_le_card hsub
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  have := hcard.trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hB))
  rw [smul_eq_mul, h2] at this
  have hpos : 0 < 2 ^ (n * n - (h * 2) * (h * 2)) := by positivity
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

/-- The shift graph on the pairs `i < j` of `Fin n`: `(i, j) ~ (j, l)`. -/
def shiftGraph (n : ℕ) : SimpleGraph {p : Fin n × Fin n // p.1 < p.2} where
  Adj x y := x.1.2 = y.1.1 ∨ y.1.2 = x.1.1
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;> exact x.2.ne h.symm⟩

/-- The orientation given by `o`: the edge `(i, j) ~ (j, l)` points to `(j, l)` iff `o (i, l)`. -/
def ori (n : ℕ) (o : Fin n × Fin n → Bool) : Digraph {p : Fin n × Fin n // p.1 < p.2} where
  Adj x y := (x.1.2 = y.1.1 ∧ o (x.1.1, y.1.2) = true) ∨ (y.1.2 = x.1.1 ∧ o (y.1.1, x.1.2) = false)

lemma ori_isOrientation (n : ℕ) (o : Fin n × Fin n → Bool) :
    (ori n o).IsOrientation (shiftGraph n) := by
  refine ⟨fun x y h => ?_, fun x y hxy => ?_⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · have hx := x.2
    have hy := y.2
    rcases hxy with h | h
    · have hne : y.1.2 ≠ x.1.1 := fun h' => by
        have : x.1.2 < y.1.2 := h ▸ hy
        exact absurd (h' ▸ this) (not_lt.mpr hx.le)
      simp only [ori, h, hne, true_and, false_and, or_false, and_true, Bool.not_eq_true]
      cases o (x.1.1, y.1.2) <;> simp
    · have hne : x.1.2 ≠ y.1.1 := fun h' => by
        have : y.1.2 < x.1.2 := h ▸ hx
        exact absurd (h' ▸ this) (not_lt.mpr hy.le)
      simp only [ori, h, hne, true_and, false_and, false_or, and_true, Bool.not_eq_true]
      cases o (y.1.1, x.1.2) <;> simp

/-- A colouring with acyclic classes has no colour that is frequent on both sides of a vertex. -/
lemma no_both {n k h : ℕ} (o : Fin n × Fin n → Bool)
    (ho : ∀ f g : Fin (h * 2) → Fin n, Function.Injective f → Function.Injective g → ¬ Bad h f g o)
    (c : {p : Fin n × Fin n // p.1 < p.2} → Fin k)
    (hc : ∀ i : Fin k, Erdos761.IsAcyclicOn (ori n o) {v | c v = i}) (α0 : Fin k) :
    ∀ j α, α ∈ inL (h * 2) (fun p => if hp : p.1 < p.2 then c ⟨p, hp⟩ else α0) j →
      α ∉ outL (h * 2) (fun p => if hp : p.1 < p.2 then c ⟨p, hp⟩ else α0) j := by
  classical
  intro j α hin hout
  set col : Fin n × Fin n → Fin k := fun p => if hp : p.1 < p.2 then c ⟨p, hp⟩ else α0
  have hS := (mem_filter.mp hin).2
  have hT := (mem_filter.mp hout).2
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hS
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hT
  let f : Fin (h * 2) → Fin n := fun x => S.orderEmbOfFin hScard x
  let g : Fin (h * 2) → Fin n := fun x => T.orderEmbOfFin hTcard x
  have hfS : ∀ x, f x < j ∧ col (f x, j) = α := fun x => by
    have := hSsub (S.orderEmbOfFin_mem hScard x)
    simpa using this
  have hgT : ∀ x, j < g x ∧ col (j, g x) = α := fun x => by
    have := hTsub (T.orderEmbOfFin_mem hTcard x)
    simpa using this
  have hbad := ho f g (S.orderEmbOfFin hScard).injective (T.orderEmbOfFin hTcard).injective
  simp only [Bad, not_forall, not_not] at hbad
  obtain ⟨p, q, hpat⟩ := hbad
  simp only [Pat, blk, Bool.and_eq_true, Bool.not_eq_true'] at hpat
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpat
  set i1 := f (finProdFinEquiv (p, 0))
  set i2 := f (finProdFinEquiv (p, 1))
  set l1 := g (finProdFinEquiv (q, 0))
  set l2 := g (finProdFinEquiv (q, 1))
  have hcol : ∀ a b (hab : a < b), col (a, b) = α → c ⟨(a, b), hab⟩ = α := fun a b hab h => by
    simpa [col, hab] using h
  let a1 : {p : Fin n × Fin n // p.1 < p.2} := ⟨(i1, j), (hfS _).1⟩
  let a2 : {p : Fin n × Fin n // p.1 < p.2} := ⟨(i2, j), (hfS _).1⟩
  let b1 : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j, l1), (hgT _).1⟩
  let b2 : {p : Fin n × Fin n // p.1 < p.2} := ⟨(j, l2), (hgT _).1⟩
  have ca1 : c a1 = α := hcol _ _ _ (hfS _).2
  have ca2 : c a2 = α := hcol _ _ _ (hfS _).2
  have cb1 : c b1 = α := hcol _ _ _ (hgT _).2
  have cb2 : c b2 = α := hcol _ _ _ (hgT _).2
  have e1 : (ori n o).Adj a1 b1 := Or.inl ⟨rfl, h1⟩
  have e2 : (ori n o).Adj b1 a2 := Or.inr ⟨rfl, h2⟩
  have e3 : (ori n o).Adj a2 b2 := Or.inl ⟨rfl, h3⟩
  have e4 : (ori n o).Adj b2 a1 := Or.inr ⟨rfl, h4⟩
  apply hc α a1
  exact Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail
    (Relation.TransGen.single ⟨ca1, cb1, e1⟩) ⟨cb1, ca2, e2⟩) ⟨ca2, cb2, e3⟩) ⟨cb2, ca1, e4⟩

lemma sq_lt_two_pow (L : ℕ) (hL : 5 ≤ L) : L * L < 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ]
    nlinarith

lemma num_bound (L : ℕ) (hL : 0 < L) :
    ((2 : ℕ) ^ L) ^ (48 * L * 2) * ((2 : ℕ) ^ L) ^ (48 * L * 2) * 15 ^ (48 * L * (48 * L)) <
      16 ^ (48 * L * (48 * L)) := by
  have e1 : ((2 : ℕ) ^ L) ^ (48 * L * 2) * ((2 : ℕ) ^ L) ^ (48 * L * 2) * 15 ^ (48 * L * (48 * L)) =
      (2 * 15 ^ 12) ^ (192 * (L * L)) := by
    rw [mul_pow]; simp only [← pow_mul]; rw [← pow_add]
    congr 1 <;> congr 1 <;> ring
  have e2 : (16 : ℕ) ^ (48 * L * (48 * L)) = (16 ^ 12) ^ (192 * (L * L)) := by
    rw [← pow_mul]; congr 1; ring
  rw [e1, e2]
  exact Nat.pow_lt_pow_left (by norm_num) (by positivity)

/-- **Shift graphs have unbounded dichromatic number.** -/
theorem shift_not_dicolorable (k : ℕ) : ∃ n, ¬ Erdos761.Dicolorable (shiftGraph n) k := by
  classical
  set L := 4 ^ k * (384 * k + 1) + 5 with hLdef
  have hL5 : 5 ≤ L := by omega
  refine ⟨2 ^ L, fun hdc => ?_⟩
  obtain ⟨o, ho⟩ := exists_good (2 ^ L) (48 * L) (num_bound L (by omega))
  obtain ⟨c, hc⟩ := hdc _ (ori_isOrientation _ o)
  have h2L : 2 ≤ 2 ^ L := Nat.le_self_pow (by omega) 2
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    exact (c ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩).elim0
  have hcore := count_core _ (no_both o ho c hc ⟨0, hk⟩)
  have hA : 4 ^ k * (4 * k * (48 * L * 2) + 1) ≤ 4 ^ k * (384 * k + 1) * L := by
    have : 4 * k * (48 * L * 2) + 1 ≤ (384 * k + 1) * L := by nlinarith
    calc _ ≤ 4 ^ k * ((384 * k + 1) * L) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hB : 4 ^ k * (384 * k + 1) * L < L * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := sq_lt_two_pow L hL5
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

/-- **The shift graphs have unbounded dichromatic number**: `δ(S_n) ≥ k + 1` for some `n`. -/
theorem shift_dichromatic (k : ℕ) :
    ∃ n, ((k + 1 : ℕ) : ℕ∞) ≤ Erdos761.dichromaticNumber (shiftGraph n) := by
  obtain ⟨n, hn⟩ := shift_not_dicolorable k
  refine ⟨n, le_iInf₂ fun j hj => ?_⟩
  have : k + 1 ≤ j := by
    by_contra hlt
    exact hn (dicolorable_mono (by omega) hj)
  exact_mod_cast this

/-! ### The sharper count: `2 ^ k` types

Only the frequent out-colours are needed to classify the vertices. If `col (i, j)` is frequent out
of `i`, it is frequent out of `j` as well (same type), hence not frequent into `j`. -/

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

/-- **Quantitative bound.** With `n = 2 ^ L`, the shift graph has no `k`-dicolouring as soon as
`2 ^ k * (384 * k * L + 1) < 2 ^ L`; so `δ(S_n) ≥ log₂ n - O(log log n)`. -/
theorem shift_not_dicolorable_of_lt (L k : ℕ) (hL : 0 < L)
    (hk : 2 ^ k * (384 * k * L + 1) < 2 ^ L) :
    ¬ Erdos761.Dicolorable (shiftGraph (2 ^ L)) k := by
  classical
  intro hdc
  obtain ⟨o, ho⟩ := exists_good (2 ^ L) (48 * L) (num_bound L hL)
  obtain ⟨c, hc⟩ := hdc _ (ori_isOrientation _ o)
  have h2L : 2 ≤ 2 ^ L := Nat.le_self_pow (by omega) 2
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    exact (c ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩).elim0
  have hcore := count_core2 _ (no_both o ho c hc ⟨0, hk0⟩)
  have : 4 * k * (48 * L * 2) = 384 * k * L := by ring
  rw [this] at hcore
  omega

/-- The quantitative bound for the dichromatic number. -/
theorem shift_dichromatic_of_lt (L k : ℕ) (hL : 0 < L)
    (hk : 2 ^ k * (384 * k * L + 1) < 2 ^ L) :
    ((k + 1 : ℕ) : ℕ∞) ≤ Erdos761.dichromaticNumber (shiftGraph (2 ^ L)) := by
  refine le_iInf₂ fun j hj => ?_
  have : k + 1 ≤ j := by
    by_contra hlt
    exact shift_not_dicolorable_of_lt L k hL hk (dicolorable_mono (by omega) hj)
  exact_mod_cast this

end E761Shift
