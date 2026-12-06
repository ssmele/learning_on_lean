import FormalConjectures.ErdosProblems.«761»
import Mathlib

/-!
Generalized shift graphs have unbounded dichromatic number.

`shiftDig n 0` is the transitive tournament on `Fin n`; `shiftDig n (j + 1)` is the line digraph of
`shiftDig n j`, whose vertices are the increasing `(j + 2)`-tuples, `x → y` when `y` is `x`
shifted by one. Its underlying graph is the shift graph on `(j + 2)`-tuples.
-/

namespace E761GenShift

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
def Bad {W : Type} (h : ℕ) (f g : Fin (h * 2) → W) (o : W × W → Bool) : Prop :=
  ∀ p q, ¬ Pat (blk h (fun x => o (f x.1, g x.2)) p q)

open Classical in
lemma card_bad {W : Type} [Fintype W] {h : ℕ} (f g : Fin (h * 2) → W) (hf : Function.Injective f)
    (hg : Function.Injective g) :
    Fintype.card {o : W × W → Bool // Bad h f g o} ≤
      15 ^ (h * h) * 2 ^ (Fintype.card W * Fintype.card W - (h * 2) * (h * 2)) := by
  classical
  let e : Fin (h * 2) × Fin (h * 2) → W × W := Prod.map f g
  have he : Function.Injective e := hf.prodMap hg
  let F : {o : W × W → Bool // Bad h f g o} →
      {M : Fin (h * 2) × Fin (h * 2) → Bool // ∀ p q, ¬ Pat (blk h M p q)} ×
        ({z : W × W // z ∉ Set.range e} → Bool) :=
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
  have hc : Fintype.card {z : W × W // z ∉ Set.range e} =
      Fintype.card W * Fintype.card W - (h * 2) * (h * 2) := by
    rw [Fintype.card_subtype_compl]
    have hr : Fintype.card {x // x ∈ Set.range e} = Fintype.card (Fin (h * 2) × Fin (h * 2)) :=
      (Fintype.card_congr (Equiv.ofInjective e he)).symm
    rw [hr]
    simp
  calc _ ≤ _ := Fintype.card_le_of_injective F hF
    _ = Fintype.card {M : Fin (h * 2) × Fin (h * 2) → Bool // ∀ p q, ¬ Pat (blk h M p q)} *
          2 ^ (Fintype.card W * Fintype.card W - (h * 2) * (h * 2)) := by
      rw [Fintype.card_prod, Fintype.card_fun, hc, Fintype.card_bool]
    _ ≤ _ := Nat.mul_le_mul_right _ (card_R h)

open Classical in
/-- Union bound: some orientation is not bad on any injective grid. -/
lemma exists_good (W : Type) [Fintype W] (h : ℕ)
    (hnum : Fintype.card W ^ (h * 2) * Fintype.card W ^ (h * 2) * 15 ^ (h * h) < 16 ^ (h * h)) :
    ∃ o : W × W → Bool, ∀ f g : Fin (h * 2) → W, Function.Injective f →
      Function.Injective g → ¬ Bad h f g o := by
  set n := Fintype.card W with hn
  by_contra H
  push Not at H
  have htn : h * 2 ≤ n := by
    obtain ⟨f, -, hf, -, -⟩ := H (fun _ => true)
    simpa using Fintype.card_le_of_injective f hf
  let I := (univ : Finset ((Fin (h * 2) → W) × (Fin (h * 2) → W))).filter
    (fun fg => Function.Injective fg.1 ∧ Function.Injective fg.2)
  have hsub : (univ : Finset (W × W → Bool)) ⊆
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
    calc I.card ≤ (univ : Finset ((Fin (h * 2) → W) × (Fin (h * 2) → W))).card :=
          card_filter_le _ _
      _ = _ := by simp [n]
  have h2 : 2 ^ (n * n) = 2 ^ (n * n - (h * 2) * (h * 2)) * 16 ^ (h * h) := by
    have hle : (h * 2) * (h * 2) ≤ n * n := Nat.mul_le_mul htn htn
    rw [show (16 : ℕ) ^ (h * h) = 2 ^ ((h * 2) * (h * 2)) by
      rw [show (h * 2) * (h * 2) = 4 * (h * h) by ring, pow_mul (2 : ℕ) 4]; norm_num, ← pow_add,
      Nat.sub_add_cancel hle]
  have hcard := card_le_card hsub
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, ← hn] at hcard
  have := hcard.trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hB))
  rw [smul_eq_mul, h2] at this
  have hpos : 0 < 2 ^ (n * n - (h * 2) * (h * 2)) := by positivity
  have := this.trans (Nat.mul_le_mul_right _ hI)
  nlinarith

/-- A finite oriented graph: irreflexive and asymmetric arc relation. -/
structure ODig where
  V : Type
  fin : Fintype V
  dec : DecidableEq V
  A : V → V → Prop
  decA : DecidableRel A
  irr : ∀ v, ¬ A v v
  asym : ∀ u v, A u v → ¬ A v u

instance (D : ODig) : Fintype D.V := D.fin
instance (D : ODig) : DecidableEq D.V := D.dec
instance (D : ODig) : DecidableRel D.A := D.decA

/-- The line digraph: arcs of `D`, with `(u, v) → (v, w)`. -/
def ODig.line (D : ODig) : ODig where
  V := {p : D.V × D.V // D.A p.1 p.2}
  fin := inferInstance
  dec := inferInstance
  A a b := a.1.2 = b.1.1
  decA := fun _ _ => inferInstance
  irr := fun a h => by
    have h2 := a.2
    rw [h] at h2
    exact D.irr _ h2
  asym := fun a b h1 h2 => by
    have hb := b.2
    rw [← h1, h2] at hb
    exact D.asym _ _ a.2 hb

/-- The transitive tournament on `Fin n`. -/
def TT (n : ℕ) : ODig where
  V := Fin n
  fin := inferInstance
  dec := inferInstance
  A := fun a b => a < b
  decA := inferInstance
  irr := fun v => lt_irrefl v
  asym := fun _ _ h => not_lt.mpr h.le

/-- `shiftDig n j`: increasing `(j + 1)`-tuples of `Fin n` with the shift arcs. -/
def shiftDig (n : ℕ) : ℕ → ODig
  | 0 => TT n
  | j + 1 => (shiftDig n j).line

/-- The underlying undirected graph. -/
def ODig.graph (D : ODig) : SimpleGraph D.V where
  Adj u v := D.A u v ∨ D.A v u
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun v h => by rcases h with h | h <;> exact D.irr v h⟩

/-- A colouring with charges: every arc inside a colour class is charged to its tail (`ch = true`)
or to its head, and every vertex carries at most `s` charges. -/
def Star (D : ODig) {C : Type} [DecidableEq C] (κ : D.V → C) (s : ℕ) : Prop :=
  ∃ ch : D.V → D.V → Bool, ∀ w,
    (univ.filter fun v => D.A w v ∧ κ w = κ v ∧ ch w v = true).card +
      (univ.filter fun u => D.A u w ∧ κ u = κ w ∧ ch u w = false).card ≤ s

/-- Arcs of `D` into `v` of colour `τ` (vertices of the line digraph). -/
def inS (D : ODig) {C : Type} [DecidableEq C] (κ : D.line.V → C) (v : D.V) (τ : C) :
    Finset D.line.V :=
  univ.filter fun a => a.1.2 = v ∧ κ a = τ

/-- Arcs of `D` out of `v` of colour `τ`. -/
def outS (D : ODig) {C : Type} [DecidableEq C] (κ : D.line.V → C) (v : D.V) (τ : C) :
    Finset D.line.V :=
  univ.filter fun a => a.1.1 = v ∧ κ a = τ

/-- Colours frequent (at least `θ` arcs) among the arcs into `v`. -/
def inL (D : ODig) {C : Type} [Fintype C] [DecidableEq C] (κ : D.line.V → C) (θ : ℕ) (v : D.V) :
    Finset C :=
  univ.filter fun τ => θ ≤ (inS D κ v τ).card

/-- Colours frequent among the arcs out of `v`. -/
def outL (D : ODig) {C : Type} [Fintype C] [DecidableEq C] (κ : D.line.V → C) (θ : ℕ) (v : D.V) :
    Finset C :=
  univ.filter fun τ => θ ≤ (outS D κ v τ).card

/-- Few arcs out of `w` have a colour that is not frequent there. -/
lemma card_Eout (D : ODig) {C : Type} [Fintype C] [DecidableEq C] (κ : D.line.V → C) (θ : ℕ)
    (w : D.V) :
    (univ.filter fun a : D.line.V => a.1.1 = w ∧ κ a ∉ outL D κ θ w).card ≤ Fintype.card C * θ := by
  rw [card_eq_sum_card_fiberwise (f := κ) (t := univ.filter (· ∉ outL D κ θ w))
    (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2⟩)]
  calc _ ≤ ∑ _τ ∈ univ.filter (· ∉ outL D κ θ w), θ := by
        apply sum_le_sum
        intro τ hτ
        have hτ' : ¬ θ ≤ (outS D κ w τ).card := fun h =>
          (mem_filter.mp hτ).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hsub : ((univ.filter fun a : D.line.V => a.1.1 = w ∧ κ a ∉ outL D κ θ w).filter
            fun a => κ a = τ) ⊆ outS D κ w τ := by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          exact mem_filter.mpr ⟨mem_univ _, ha.1.1, ha.2⟩
        exact (card_le_card hsub).trans (by omega)
    _ ≤ ∑ _τ : C, θ := sum_le_sum_of_subset (subset_univ _)
    _ = Fintype.card C * θ := by simp

/-- Few arcs into `w` have a colour that is not frequent there. -/
lemma card_Ein (D : ODig) {C : Type} [Fintype C] [DecidableEq C] (κ : D.line.V → C) (θ : ℕ)
    (w : D.V) :
    (univ.filter fun a : D.line.V => a.1.2 = w ∧ κ a ∉ inL D κ θ w).card ≤ Fintype.card C * θ := by
  rw [card_eq_sum_card_fiberwise (f := κ) (t := univ.filter (· ∉ inL D κ θ w))
    (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.2⟩)]
  calc _ ≤ ∑ _τ ∈ univ.filter (· ∉ inL D κ θ w), θ := by
        apply sum_le_sum
        intro τ hτ
        have hτ' : ¬ θ ≤ (inS D κ w τ).card := fun h =>
          (mem_filter.mp hτ).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hsub : ((univ.filter fun a : D.line.V => a.1.2 = w ∧ κ a ∉ inL D κ θ w).filter
            fun a => κ a = τ) ⊆ inS D κ w τ := by
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          exact mem_filter.mpr ⟨mem_univ _, ha.1.1, ha.2⟩
        exact (card_le_card hsub).trans (by omega)
    _ ≤ ∑ _τ : C, θ := sum_le_sum_of_subset (subset_univ _)
    _ = Fintype.card C * θ := by simp

/-- **Types.** If no colour is frequent on both sides of any vertex, colouring each vertex of `D`
by its pair of frequent-colour sets gives a colouring with charges. -/
lemma typesStar (D : ODig) {C : Type} [Fintype C] [DecidableEq C] (κ : D.line.V → C) (θ : ℕ)
    (hnb : ∀ v τ, θ ≤ (inS D κ v τ).card → ¬ θ ≤ (outS D κ v τ).card) :
    Star D (fun v => (inL D κ θ v, outL D κ θ v)) (2 * Fintype.card C * θ) := by
  refine ⟨fun u v => if h : D.A u v then decide (κ ⟨(u, v), h⟩ ∉ outL D κ θ u) else true,
    fun w => ?_⟩
  have h1 : (univ.filter fun v => D.A w v ∧ (inL D κ θ w, outL D κ θ w) =
        (inL D κ θ v, outL D κ θ v) ∧
        (if h : D.A w v then decide (κ ⟨(w, v), h⟩ ∉ outL D κ θ w) else true) = true) ⊆
      (univ.filter fun a : D.line.V => a.1.1 = w ∧ κ a ∉ outL D κ θ w).image
        (fun a => a.1.2) := by
    intro v hv
    obtain ⟨hA, -, hch⟩ := (mem_filter.mp hv).2
    rw [dif_pos hA, decide_eq_true_eq] at hch
    exact mem_image.mpr ⟨⟨(w, v), hA⟩, mem_filter.mpr ⟨mem_univ _, rfl, hch⟩, rfl⟩
  have h2 : (univ.filter fun u => D.A u w ∧ (inL D κ θ u, outL D κ θ u) =
        (inL D κ θ w, outL D κ θ w) ∧
        (if h : D.A u w then decide (κ ⟨(u, w), h⟩ ∉ outL D κ θ u) else true) = false) ⊆
      (univ.filter fun a : D.line.V => a.1.2 = w ∧ κ a ∉ inL D κ θ w).image
        (fun a => a.1.1) := by
    intro u hu
    obtain ⟨hA, hty, hch⟩ := (mem_filter.mp hu).2
    rw [dif_pos hA, decide_eq_false_iff_not, not_not] at hch
    have hout : κ ⟨(u, w), hA⟩ ∈ outL D κ θ w := by
      have := congrArg Prod.snd hty
      simp only at this
      rwa [← this]
    refine mem_image.mpr ⟨⟨(u, w), hA⟩, mem_filter.mpr ⟨mem_univ _, rfl, fun hin => ?_⟩, rfl⟩
    exact hnb w _ (mem_filter.mp hin).2 (mem_filter.mp hout).2
  have := add_le_add ((card_le_card h1).trans (card_image_le.trans (card_Eout D κ θ w)))
    ((card_le_card h2).trans (card_image_le.trans (card_Ein D κ θ w)))
  linarith

/-- **Lift.** A colouring with charges of the line digraph has no colour frequent (more than
`2 s` arcs) on both sides of a vertex. -/
lemma lift_nb (D : ODig) {C : Type} [DecidableEq C] (κ : D.line.V → C) (s : ℕ)
    (hs : Star D.line κ s) :
    ∀ v τ, 2 * s + 1 ≤ (inS D κ v τ).card → ¬ 2 * s + 1 ≤ (outS D κ v τ).card := by
  obtain ⟨ch, hch⟩ := hs
  intro v τ hA hB
  set A := inS D κ v τ
  set B := outS D κ v τ
  have hmemA : ∀ a ∈ A, a.1.2 = v ∧ κ a = τ := fun a ha => (mem_filter.mp ha).2
  have hmemB : ∀ b ∈ B, b.1.1 = v ∧ κ b = τ := fun b hb => (mem_filter.mp hb).2
  have hT : ((A ×ˢ B).filter fun p => ch p.1 p.2 = true).card ≤ A.card * s := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
      (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
    calc _ ≤ ∑ _a ∈ A, s := by
          apply sum_le_sum
          intro a ha
          refine le_trans (card_le_card_of_injOn Prod.snd
            (t := univ.filter fun b => D.line.A a b ∧ κ a = κ b ∧ ch a b = true) ?_ ?_)
            (le_trans (Nat.le_add_right _ _) (hch a))
          · intro p hp
            simp only [mem_filter, mem_coe, mem_product] at hp
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hp
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, h3⟩
            · show p.1.1.2 = p.2.1.1
              rw [(hmemA _ h1).1, (hmemB _ h2).1]
            · rw [(hmemA _ h1).2, (hmemB _ h2).2]
          · intro p hp p' hp' h
            simp only [mem_filter, mem_coe] at hp hp'
            exact Prod.ext (hp.2.trans hp'.2.symm) h
      _ = A.card * s := by simp
  have hF : ((A ×ˢ B).filter fun p => ¬ ch p.1 p.2 = true).card ≤ B.card * s := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := B)
      (fun p hp => (mem_product.mp (mem_filter.mp hp).1).2)]
    calc _ ≤ ∑ _b ∈ B, s := by
          apply sum_le_sum
          intro b hb
          refine le_trans (card_le_card_of_injOn Prod.fst
            (t := univ.filter fun a => D.line.A a b ∧ κ a = κ b ∧ ch a b = false) ?_ ?_)
            (le_trans (Nat.le_add_left _ _) (hch b))
          · intro p hp
            simp only [mem_filter, mem_coe, mem_product] at hp
            obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hp
            refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, by simpa using h3⟩
            · show p.1.1.2 = p.2.1.1
              rw [(hmemA _ h1).1, (hmemB _ h2).1]
            · rw [(hmemA _ h1).2, (hmemB _ h2).2]
          · intro p hp p' hp' h
            simp only [mem_filter, mem_coe] at hp hp'
            exact Prod.ext h (hp.2.trans hp'.2.symm)
      _ = B.card * s := by simp
  have htot := card_filter_add_card_filter_not (s := A ×ˢ B)
    (p := fun p => ch p.1 p.2 = true)
  rw [card_product] at htot
  nlinarith

/-- The orientation of the line graph given by `o`: the edge `(u, v) ~ (v, w)` points to `(v, w)`
iff `o (u, w)`. -/
def oriL (D : ODig) (o : D.V × D.V → Bool) : Digraph D.line.V where
  Adj a b := (a.1.2 = b.1.1 ∧ o (a.1.1, b.1.2) = true) ∨ (b.1.2 = a.1.1 ∧ o (b.1.1, a.1.2) = false)

lemma oriL_isOrientation (D : ODig) (o : D.V × D.V → Bool) :
    (oriL D o).IsOrientation D.line.graph := by
  refine ⟨fun a b h => ?_, fun a b hab => ?_⟩
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rcases hab with h | h
    · have h' : a.1.2 = b.1.1 := h
      have hne : b.1.2 ≠ a.1.1 := fun h2 => D.line.asym a b h' h2
      simp only [oriL, h', hne, true_and, false_and, or_false, and_true, Bool.not_eq_true]
      cases o (a.1.1, b.1.2) <;> simp
    · have h' : b.1.2 = a.1.1 := h
      have hne : a.1.2 ≠ b.1.1 := fun h2 => D.line.asym b a h' h2
      simp only [oriL, h', hne, true_and, false_and, false_or, and_true, Bool.not_eq_true]
      cases o (b.1.1, a.1.2) <;> simp

/-- **Base.** In a colouring of the line graph with acyclic classes (for the orientation given by
a good `o`), no colour is frequent (at least `2 h` arcs) on both sides of a vertex. -/
lemma base_nb (D : ODig) {k h : ℕ} (o : D.V × D.V → Bool)
    (ho : ∀ f g : Fin (h * 2) → D.V, Function.Injective f → Function.Injective g → ¬ Bad h f g o)
    (c : D.line.V → Fin k) (hc : ∀ i : Fin k, Erdos761.IsAcyclicOn (oriL D o) {v | c v = i}) :
    ∀ v α, h * 2 ≤ (inS D c v α).card → ¬ h * 2 ≤ (outS D c v α).card := by
  intro v α hS hT
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hS
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hT
  let eS : Fin (h * 2) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let eT : Fin (h * 2) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  have hSm : ∀ x, (eS x : D.line.V).1.2 = v ∧ c (eS x) = α := fun x =>
    (mem_filter.mp (hSsub (eS x).2)).2
  have hTm : ∀ x, (eT x : D.line.V).1.1 = v ∧ c (eT x) = α := fun x =>
    (mem_filter.mp (hTsub (eT x).2)).2
  let f : Fin (h * 2) → D.V := fun x => (eS x : D.line.V).1.1
  let g : Fin (h * 2) → D.V := fun x => (eT x : D.line.V).1.2
  have hf : Function.Injective f := by
    intro x y hxy
    apply eS.injective
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext hxy ((hSm x).1.trans (hSm y).1.symm)
  have hg : Function.Injective g := by
    intro x y hxy
    apply eT.injective
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext ((hTm x).1.trans (hTm y).1.symm) hxy
  have hbad := ho f g hf hg
  simp only [Bad, not_forall, not_not] at hbad
  obtain ⟨p, q, hpat⟩ := hbad
  simp only [Pat, blk, Bool.and_eq_true, Bool.not_eq_true'] at hpat
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hpat
  have e1 : (oriL D o).Adj (eS (finProdFinEquiv (p, 0))) (eT (finProdFinEquiv (q, 0))) :=
    Or.inl ⟨(hSm _).1.trans (hTm _).1.symm, h1⟩
  have e2 : (oriL D o).Adj (eT (finProdFinEquiv (q, 0))) (eS (finProdFinEquiv (p, 1))) :=
    Or.inr ⟨(hSm _).1.trans (hTm _).1.symm, h2⟩
  have e3 : (oriL D o).Adj (eS (finProdFinEquiv (p, 1))) (eT (finProdFinEquiv (q, 1))) :=
    Or.inl ⟨(hSm _).1.trans (hTm _).1.symm, h3⟩
  have e4 : (oriL D o).Adj (eT (finProdFinEquiv (q, 1))) (eS (finProdFinEquiv (p, 0))) :=
    Or.inr ⟨(hSm _).1.trans (hTm _).1.symm, h4⟩
  apply hc α (eS (finProdFinEquiv (p, 0)))
  exact Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.tail
    (Relation.TransGen.single ⟨(hSm _).2, (hTm _).2, e1⟩) ⟨(hTm _).2, (hSm _).2, e2⟩)
    ⟨(hSm _).2, (hTm _).2, e3⟩) ⟨(hTm _).2, (hSm _).2, e4⟩

/-- **End.** On the transitive tournament, a colouring with charges has small classes. -/
lemma star_TT {n s : ℕ} {C : Type} [Fintype C] [DecidableEq C] (κ : Fin n → C)
    (hs : Star (TT n) κ s) : n ≤ Fintype.card C * (4 * s + 1) := by
  obtain ⟨ch0, hch⟩ := hs
  let ch : Fin n → Fin n → Bool := ch0
  have hch' : ∀ w : Fin n, (univ.filter fun v : Fin n => w < v ∧ κ w = κ v ∧ ch w v = true).card +
      (univ.filter fun u : Fin n => u < w ∧ κ u = κ w ∧ ch u w = false).card ≤ s := hch
  by_contra hn
  push Not at hn
  obtain ⟨τ0, -, hQ⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin n))) (t := (univ : Finset C)) (f := κ) (n := 4 * s + 1)
    (fun _ _ => mem_univ _) (by rw [card_univ, card_univ, Fintype.card_fin]; exact hn)
  set Q := univ.filter fun j => κ j = τ0
  set q := Q.card
  have hκ : ∀ a ∈ Q, κ a = τ0 := fun a ha => (mem_filter.mp ha).2
  let A := (Q ×ˢ Q).filter fun p : Fin n × Fin n => p.1 < p.2
  have hT : (A.filter fun p => ch p.1 p.2 = true).card ≤ q * s := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Q)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)]
    calc _ ≤ ∑ _a ∈ Q, s := by
          apply sum_le_sum
          intro a ha
          refine le_trans (card_le_card_of_injOn Prod.snd
            (t := univ.filter fun v : Fin n => a < v ∧ κ a = κ v ∧ ch a v = true) ?_ ?_)
            (le_trans (Nat.le_add_right _ _) (hch' a))
          · intro p hp
            simp only [A, mem_filter, mem_coe, mem_product] at hp
            obtain ⟨⟨⟨⟨h1, h2⟩, hlt⟩, h3⟩, rfl⟩ := hp
            exact mem_filter.mpr ⟨mem_univ _, hlt, (hκ _ h1).trans (hκ _ h2).symm, h3⟩
          · intro p hp p' hp' h
            simp only [A, mem_filter, mem_coe] at hp hp'
            exact Prod.ext (hp.2.trans hp'.2.symm) h
      _ = q * s := by simp [q]
  have hF : (A.filter fun p => ¬ ch p.1 p.2 = true).card ≤ q * s := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := Q)
      (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)]
    calc _ ≤ ∑ _b ∈ Q, s := by
          apply sum_le_sum
          intro b hb
          refine le_trans (card_le_card_of_injOn Prod.fst
            (t := univ.filter fun u : Fin n => u < b ∧ κ u = κ b ∧ ch u b = false) ?_ ?_)
            (le_trans (Nat.le_add_left _ _) (hch' b))
          · intro p hp
            simp only [A, mem_filter, mem_coe, mem_product] at hp
            obtain ⟨⟨⟨⟨h1, h2⟩, hlt⟩, h3⟩, rfl⟩ := hp
            exact mem_filter.mpr ⟨mem_univ _, hlt, (hκ _ h1).trans (hκ _ h2).symm,
              by simpa using h3⟩
          · intro p hp p' hp' h
            simp only [A, mem_filter, mem_coe] at hp hp'
            exact Prod.ext h (hp.2.trans hp'.2.symm)
      _ = q * s := by simp [q]
  have htot := card_filter_add_card_filter_not (s := A) (p := fun p => ch p.1 p.2 = true)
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
  have key : q * q ≤ q * (4 * s + 1) := by
    have : q * (4 * s + 1) = q * (4 * s) + q := by ring
    have : q * q - q ≤ q * (4 * s) := by nlinarith
    omega
  have := Nat.le_of_mul_le_mul_left key (by omega)
  omega

/-- The bound after descending `j` levels. -/
def F : ℕ → ℕ → ℕ → ℕ
  | 0, c, s => c * (4 * s + 1)
  | j + 1, c, s => F j (4 ^ c) (2 * c * (2 * s + 1))

lemma card_types (C : Type) [Fintype C] :
    Fintype.card (Finset C × Finset C) = 4 ^ Fintype.card C := by
  rw [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  norm_num

/-- **Descent.** A colouring with charges of `shiftDig n j` forces `n ≤ F j |C| s`. -/
theorem star_bound (n : ℕ) : ∀ (j : ℕ) (C : Type) [Fintype C] [DecidableEq C]
    (κ : (shiftDig n j).V → C) (s : ℕ), Star (shiftDig n j) κ s → n ≤ F j (Fintype.card C) s := by
  intro j
  induction j with
  | zero =>
    intro C _ _ κ s hs
    exact star_TT κ hs
  | succ j ih =>
    intro C _ _ κ s hs
    have hnb := lift_nb (shiftDig n j) κ s hs
    have hst := typesStar (shiftDig n j) κ (2 * s + 1) hnb
    have := ih (Finset C × Finset C) _ (2 * Fintype.card C * (2 * s + 1)) hst
    rw [card_types] at this
    exact this

/-- A linear-in-`s` bound for `F`. -/
def G : ℕ → ℕ → ℕ
  | 0, c => 4 * c
  | j + 1, c => G j (4 ^ c) * (4 * c + 1)

lemma F_le : ∀ j c s, F j c s ≤ G j c * (s + 1)
  | 0, c, s => by
    simp only [F, G]
    nlinarith
  | j + 1, c, s => by
    simp only [F, G]
    calc F j (4 ^ c) (2 * c * (2 * s + 1)) ≤ G j (4 ^ c) * (2 * c * (2 * s + 1) + 1) := F_le j _ _
      _ ≤ G j (4 ^ c) * ((4 * c + 1) * (s + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = _ := by ring

lemma card_shift (n : ℕ) : ∀ j, Fintype.card (shiftDig n j).V ≤ n ^ (2 ^ j)
  | 0 => by
    show Fintype.card (Fin n) ≤ n ^ (2 ^ 0)
    simp
  | j + 1 => by
    have ih := card_shift n j
    calc Fintype.card (shiftDig n (j + 1)).V
        ≤ Fintype.card ((shiftDig n j).V × (shiftDig n j).V) := Fintype.card_subtype_le _
      _ = Fintype.card (shiftDig n j).V * Fintype.card (shiftDig n j).V := Fintype.card_prod _ _
      _ ≤ n ^ (2 ^ j) * n ^ (2 ^ j) := Nat.mul_le_mul ih ih
      _ = n ^ (2 ^ (j + 1)) := by rw [← pow_add]; ring_nf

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

/-- **Generalized shift graphs have unbounded dichromatic number**: for every `j` and `k`, the
shift graph on `(j + 2)`-tuples of `Fin n` is not `k`-dicolourable once `n` is large. -/
theorem genShift_not_dicolorable (j k : ℕ) :
    ∃ n, ¬ Erdos761.Dicolorable (shiftDig n (j + 1)).graph k := by
  set B := G j (4 ^ k) * (192 * k * 2 ^ j + 1) with hB
  set L := B + 5 with hL
  set M := L * 2 ^ j with hM
  refine ⟨2 ^ L, fun hdc => ?_⟩
  have hcard : Fintype.card (shiftDig (2 ^ L) j).V ≤ 2 ^ M := by
    refine (card_shift _ j).trans (le_of_eq ?_)
    rw [← pow_mul]
  have hnum : Fintype.card (shiftDig (2 ^ L) j).V ^ (48 * M * 2) *
      Fintype.card (shiftDig (2 ^ L) j).V ^ (48 * M * 2) * 15 ^ (48 * M * (48 * M)) <
        16 ^ (48 * M * (48 * M)) := by
    refine lt_of_le_of_lt ?_ (num_bound M (by positivity))
    gcongr
  obtain ⟨o, ho⟩ := exists_good _ (48 * M) hnum
  obtain ⟨c, hc⟩ := hdc (oriL (shiftDig (2 ^ L) j) o) (oriL_isOrientation _ o)
  have hnb := base_nb (shiftDig (2 ^ L) j) o ho c hc
  have hst := typesStar (shiftDig (2 ^ L) j) c (48 * M * 2) hnb
  have hb := star_bound (2 ^ L) j _ _ _ hst
  rw [card_types, Fintype.card_fin] at hb
  have hF := F_le j (4 ^ k) (2 * k * (48 * M * 2))
  have hle : G j (4 ^ k) * (2 * k * (48 * M * 2) + 1) ≤ B * L := by
    have h1 : 2 * k * (48 * M * 2) + 1 ≤ (192 * k * 2 ^ j + 1) * L := by
      rw [hM]
      have : 1 ≤ L := by omega
      nlinarith
    calc _ ≤ G j (4 ^ k) * ((192 * k * 2 ^ j + 1) * L) := Nat.mul_le_mul_left _ h1
      _ = B * L := by rw [hB]; ring
  have hBL : B * L < L * L := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := sq_lt_two_pow L (by omega)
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

/-- **Generalized shift graphs**: `δ ≥ k + 1` for the shift graph on `(j + 2)`-tuples of some
`Fin n`. -/
theorem genShift_dichromatic (j k : ℕ) :
    ∃ n, ((k + 1 : ℕ) : ℕ∞) ≤ Erdos761.dichromaticNumber (shiftDig n (j + 1)).graph := by
  obtain ⟨n, hn⟩ := genShift_not_dicolorable j k
  refine ⟨n, le_iInf₂ fun i hi => ?_⟩
  have : k + 1 ≤ i := by
    by_contra hlt
    exact hn (dicolorable_mono (by omega) hi)
  exact_mod_cast this

/-- Dicolourability passes to an isomorphic copy. -/
lemma dicolorable_comap {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) {j : ℕ}
    (h : Erdos761.Dicolorable G j) : Erdos761.Dicolorable (G.comap e) j := by
  intro D' hD'
  let D : Digraph V := ⟨fun u v => D'.Adj (e.symm u) (e.symm v)⟩
  have hD : D.IsOrientation G := by
    refine ⟨fun u v huv => ?_, fun u v huv => ?_⟩
    · have := hD'.1 _ _ huv
      simpa [SimpleGraph.comap_adj] using this
    · exact hD'.2 (e.symm u) (e.symm v) (by simpa [SimpleGraph.comap_adj] using huv)
  obtain ⟨c, hc⟩ := h D hD
  refine ⟨fun x => c (e x), fun i x hx => ?_⟩
  apply hc i (e x)
  have hlift : ∀ a b : W, Relation.TransGen
      (fun a b => a ∈ {v | c (e v) = i} ∧ b ∈ {v | c (e v) = i} ∧ D'.Adj a b) a b →
      Relation.TransGen (fun u v => u ∈ {v | c v = i} ∧ v ∈ {v | c v = i} ∧ D.Adj u v)
        (e a) (e b) := by
    intro a b hab
    induction hab with
    | single h =>
      refine Relation.TransGen.single ⟨h.1, h.2.1, ?_⟩
      show D'.Adj (e.symm (e _)) (e.symm (e _))
      simpa using h.2.2
    | tail _ h ih =>
      refine ih.tail ⟨h.1, h.2.1, ?_⟩
      show D'.Adj (e.symm (e _)) (e.symm (e _))
      simpa using h.2.2
  exact hlift x x hx

/-- The dichromatic number of an isomorphic copy is a lower bound. -/
lemma dichromatic_of_comap {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) {k : ℕ}
    (h : (k : ℕ∞) ≤ Erdos761.dichromaticNumber (G.comap e)) :
    (k : ℕ∞) ≤ Erdos761.dichromaticNumber G := by
  unfold Erdos761.dichromaticNumber at h ⊢
  exact le_iInf₂ fun j hj => h.trans (iInf₂_le j (dicolorable_comap G e hj))

/-- Increasing `(d + 1)`-tuples of `Fin n`. -/
abbrev Tup (n d : ℕ) := {x : Fin (d + 1) → Fin n // StrictMono x}

/-- `y` continues `x` by one step: the shift relation, plus `x 0 < y (last)` (automatic when
`d ≥ 1`, and the tournament relation when `d = 0`). -/
def R {n d : ℕ} (x y : Tup n d) : Prop :=
  x.1 0 < y.1 (Fin.last d) ∧ ∀ i : Fin d, x.1 i.succ = y.1 i.castSucc

lemma R_lt {n d : ℕ} {x y : Tup n d} (h : R x y) : x.1 0 < y.1 0 := by
  cases d with
  | zero => exact h.1
  | succ d =>
    have h1 : x.1 0 < x.1 1 := x.2 (by simp [Fin.lt_def])
    have h2 := h.2 0
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at h2
    exact h2 ▸ h1

lemma cons_mono {n d : ℕ} {a : Fin n} {y : Tup n d} (h : a < y.1 0) :
    StrictMono (Fin.cons a y.1 : Fin (d + 2) → Fin n) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  induction i using Fin.cases with
  | zero => simpa using h
  | succ i =>
    simp only [Fin.cons_succ, ← Fin.succ_castSucc]
    exact y.2 Fin.castSucc_lt_succ

lemma init_cons {n d : ℕ} {x y : Tup n d} (h : R x y) :
    Fin.init (Fin.cons (x.1 0) y.1 : Fin (d + 2) → Fin n) = x.1 := by
  funext i
  induction i using Fin.cases with
  | zero => simp [Fin.init]
  | succ i =>
    simp only [Fin.init, ← Fin.succ_castSucc, Fin.cons_succ]
    exact (h.2 i).symm

/-- Two overlapping tuples glue to a longer one. -/
def glue {n d : ℕ} : {p : Tup n d × Tup n d // R p.1 p.2} ≃ Tup n (d + 1) where
  toFun p := ⟨Fin.cons (p.1.1.1 0) p.1.2.1, cons_mono (R_lt p.2)⟩
  invFun z := ⟨(⟨Fin.init z.1, z.2.comp (Fin.strictMono_castSucc)⟩,
      ⟨Fin.tail z.1, z.2.comp (Fin.strictMono_succ)⟩),
    ⟨z.2 (by simp [Fin.lt_def]), fun i => by
      show z.1 (Fin.castSucc i.succ) = z.1 (Fin.succ i.castSucc)
      rw [Fin.succ_castSucc]⟩⟩
  left_inv p := by
    obtain ⟨⟨x, y⟩, h⟩ := p
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (init_cons h)
    · apply Subtype.ext
      show Fin.tail (Fin.cons (x.1 0) y.1 : Fin (d + 2) → Fin n) = y.1
      exact Fin.tail_cons _ _
  right_inv z := by
    apply Subtype.ext
    exact Fin.cons_self_tail z.1

/-- `shiftDig n d` is the digraph of increasing `(d + 1)`-tuples under `R`. -/
def emb (n : ℕ) : ∀ d, {f : (shiftDig n d).V ≃ Tup n d //
    ∀ u v, (shiftDig n d).A u v ↔ R (f u) (f v)}
  | 0 => ⟨{ toFun := fun v => ⟨fun _ => v, fun i j hij => absurd hij (by omega)⟩
            invFun := fun x => x.1 0
            left_inv := fun _ => rfl
            right_inv := fun x => Subtype.ext (funext fun i => by
              have hi : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
              subst hi
              rfl) },
          fun u v => by
            show @LT.lt (Fin n) _ u v ↔ _
            constructor
            · intro h
              exact ⟨h, fun i => i.elim0⟩
            · intro h
              exact h.1⟩
  | d + 1 =>
    match emb n d with
    | ⟨f, hf⟩ =>
      let F : (shiftDig n (d + 1)).V ≃ Tup n (d + 1) :=
        (Equiv.subtypeEquiv (f.prodCongr f) (fun p => by
          show _ ↔ R (f p.1) (f p.2)
          exact hf p.1 p.2)).trans glue
      have hF : ∀ c, (F c).1 = Fin.cons ((f c.1.1).1 0) (f c.1.2).1 := fun _ => rfl
      ⟨F, fun a b => by
        show a.1.2 = b.1.1 ↔ R (F a) (F b)
        unfold R
        rw [hF a, hF b]
        have hb := init_cons ((hf _ _).mp b.2)
        constructor
        · intro hab
          refine ⟨?_, fun i => ?_⟩
          · have m1 := cons_mono (R_lt ((hf _ _).mp a.2))
            have m2 := cons_mono (R_lt ((hf _ _).mp b.2))
            have e1 : (Fin.cons ((f a.1.1).1 0) (f a.1.2).1 : Fin (d + 2) → Fin n) 0 <
                (Fin.cons ((f a.1.1).1 0) (f a.1.2).1 : Fin (d + 2) → Fin n) 1 :=
              m1 (by simp [Fin.lt_def])
            have e2 : (Fin.cons ((f b.1.1).1 0) (f b.1.2).1 : Fin (d + 2) → Fin n) 0 ≤
                (Fin.cons ((f b.1.1).1 0) (f b.1.2).1 : Fin (d + 2) → Fin n) (Fin.last (d + 1)) :=
              m2.monotone (Fin.zero_le _)
            simp only [Fin.cons_zero] at e1 e2 ⊢
            rw [show (1 : Fin (d + 2)) = Fin.succ 0 from rfl, Fin.cons_succ, hab] at e1
            exact lt_of_lt_of_le e1 e2
          · rw [Fin.cons_succ]
            have := congrFun hb i
            simp only [Fin.init] at this
            rw [this, hab]
        · rintro ⟨-, hs⟩
          apply f.injective
          apply Subtype.ext
          funext i
          have := congrFun hb i
          simp only [Fin.init] at this
          rw [← this, ← hs i, Fin.cons_succ]⟩

/-- **The shift graph on increasing `(d + 2)`-tuples of `Fin n`**: `x ~ y` when `y` is `x` shifted
by one place, or `x` is `y` shifted. -/
def tupleShift (n d : ℕ) : SimpleGraph {x : Fin (d + 2) → Fin n // StrictMono x} where
  Adj x y := (∀ i : Fin (d + 1), x.1 i.succ = y.1 i.castSucc) ∨
    (∀ i : Fin (d + 1), y.1 i.succ = x.1 i.castSucc)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => by
    have hx : x.1 (Fin.castSucc 0) < x.1 (Fin.succ 0) := x.2 Fin.castSucc_lt_succ
    rcases h with h | h <;> exact absurd (h 0) (ne_of_gt hx)⟩

lemma R_iff_shift {n d : ℕ} (x y : Tup n (d + 1)) :
    R x y ↔ ∀ i : Fin (d + 1), x.1 i.succ = y.1 i.castSucc := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : x.1 0 < x.1 1 := x.2 (by simp [Fin.lt_def])
  have h2 := h 0
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero] at h2
  exact lt_of_lt_of_le (h2 ▸ h1) (y.2.monotone (Fin.zero_le _))

/-- **Main theorem (tuple form).** For every `d` and `k`, the shift graph on increasing
`(d + 2)`-tuples of `Fin n` has dichromatic number at least `k + 1` once `n` is large. -/
theorem tupleShift_dichromatic (d k : ℕ) :
    ∃ n, ((k + 1 : ℕ) : ℕ∞) ≤ Erdos761.dichromaticNumber (tupleShift n d) := by
  obtain ⟨n, hn⟩ := genShift_dichromatic d k
  refine ⟨n, ?_⟩
  obtain ⟨f, hf⟩ := emb n (d + 1)
  apply dichromatic_of_comap (tupleShift n d) f
  have hG : (tupleShift n d).comap f = (shiftDig n (d + 1)).graph := by
    ext u v
    simp only [SimpleGraph.comap_adj]
    show _ ↔ (shiftDig n (d + 1)).A u v ∨ (shiftDig n (d + 1)).A v u
    rw [hf, hf, R_iff_shift, R_iff_shift]
    rfl
  rw [hG]
  exact hn

end E761GenShift
