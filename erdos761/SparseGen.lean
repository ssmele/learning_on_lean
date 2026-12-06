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

namespace E761SparseGen

open Finset E761GenShift

/-- Grid positions over an arbitrary vertex type. -/
abbrev PosW {W : Type} {t : ℕ} (adj : W → W → Prop) (f g : Fin t → W) :=
  {q : Fin t × Fin t // adj (f q.1) (g q.2)}

def arcsW {W : Type} {t : ℕ} {adj : W → W → Prop} {f g : Fin t → W} (b : PosW adj f g → Bool) :
    Fin t ⊕ Fin t → Fin t ⊕ Fin t → Prop
  | Sum.inl a, Sum.inr c => ∃ h : adj (f a) (g c), b ⟨(a, c), h⟩ = true
  | Sum.inr c, Sum.inl a => ∃ h : adj (f a) (g c), b ⟨(a, c), h⟩ = false
  | _, _ => False

lemma arcsW_det {W : Type} {t : ℕ} {adj : W → W → Prop} {f g : Fin t → W}
    (b b' : PosW adj f g → Bool) (r : Fin t ⊕ Fin t → ℕ)
    (hb : ∀ x y, arcsW b x y → r y < r x) (hb' : ∀ x y, arcsW b' x y → r y < r x) : b = b' := by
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

def BadW {W : Type} {t : ℕ} (adj : W → W → Prop) (f g : Fin t → W) (o : W × W → Bool) : Prop :=
  ∀ x, ¬ Relation.TransGen (arcsW (fun q : PosW adj f g => o (f q.1.1, g q.1.2))) x x

open Classical in
lemma card_badW {W : Type} [Fintype W] {t : ℕ} (adj : W → W → Prop) (f g : Fin t → W)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Fintype.card {o : W × W → Bool // BadW adj f g o} ≤
      (2 * t + 1) ^ (2 * t) * 2 ^ (Fintype.card W * Fintype.card W -
        Fintype.card (PosW adj f g)) := by
  let e : PosW adj f g → W × W := fun q => (f q.1.1, g q.1.2)
  have he : Function.Injective e := by
    intro q q' h
    apply Subtype.ext
    exact Prod.ext (hf (congrArg Prod.fst h)) (hg (congrArg Prod.snd h))
  let F : {o : W × W → Bool // BadW adj f g o} →
      {b : PosW adj f g → Bool // ∀ x, ¬ Relation.TransGen (arcsW b) x x} ×
        ({z : W × W // z ∉ Set.range e} → Bool) :=
    fun o => (⟨fun q => o.1 (e q), o.2⟩, fun z => o.1 z.1)
  have hF : Function.Injective F := by
    intro o o' hoo
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ Set.range e
    · obtain ⟨q, rfl⟩ := hz
      exact congrFun (congrArg (fun w => w.1.1) hoo) q
    · exact congrFun (congrArg (fun w => w.2) hoo) ⟨z, hz⟩
  have hc : Fintype.card {z : W × W // z ∉ Set.range e} =
      Fintype.card W * Fintype.card W - Fintype.card (PosW adj f g) := by
    rw [Fintype.card_subtype_compl]
    have hr : Fintype.card {x // x ∈ Set.range e} = Fintype.card (PosW adj f g) :=
      (Fintype.card_congr (Equiv.ofInjective e he)).symm
    rw [hr, Fintype.card_prod]
  have hA := E761Sparse.card_acyclic (X := Fin t ⊕ Fin t) (P := PosW adj f g) (fun b => arcsW b)
    (fun b b' r h h' => arcsW_det b b' r h h')
  rw [Fintype.card_sum, Fintype.card_fin, ← two_mul] at hA
  have h1 := Fintype.card_le_of_injective F hF
  rw [Fintype.card_prod, Fintype.card_fun, hc, Fintype.card_bool] at h1
  exact h1.trans (Nat.mul_le_mul_right _ hA)

open Classical in
lemma exists_goodW {W : Type} [Fintype W] {t : ℕ} (adj : W → W → W → Prop)
    (ok : W → (Fin t → W) → (Fin t → W) → Prop) (E : ℕ)
    (hE : ∀ j f g, ok j f g → Function.Injective f → Function.Injective g →
      E ≤ Fintype.card (PosW (adj j) f g))
    (hnum : Fintype.card W * (Fintype.card W ^ t * Fintype.card W ^ t * (2 * t + 1) ^ (2 * t)) <
      2 ^ E) :
    ∃ o : W × W → Bool, ∀ j f g, ok j f g → Function.Injective f →
      Function.Injective g → ¬ BadW (adj j) f g o := by
  by_contra H
  push Not at H
  set n := Fintype.card W
  obtain ⟨j0, f0, g0, hok0, hf0, hg0, -⟩ := H (fun _ => true)
  have hEn : E ≤ n * n := by
    refine (hE j0 f0 g0 hok0 hf0 hg0).trans ?_
    calc Fintype.card (PosW (adj j0) f0 g0) ≤ Fintype.card (W × W) :=
          Fintype.card_le_of_injective (fun q => (f0 q.1.1, g0 q.1.2)) (by
            intro q q' h
            apply Subtype.ext
            exact Prod.ext (hf0 (congrArg Prod.fst h)) (hg0 (congrArg Prod.snd h)))
      _ = n * n := Fintype.card_prod _ _
  let I := (univ : Finset (W × ((Fin t → W) × (Fin t → W)))).filter
    (fun w => ok w.1 w.2.1 w.2.2 ∧ Function.Injective w.2.1 ∧ Function.Injective w.2.2)
  have hsub : (univ : Finset (W × W → Bool)) ⊆
      I.biUnion (fun w => univ.filter (BadW (adj w.1) w.2.1 w.2.2)) := by
    intro o _
    obtain ⟨j, f, g, hok, hf, hg, hb⟩ := H o
    exact mem_biUnion.mpr ⟨(j, f, g), mem_filter.mpr ⟨mem_univ _, hok, hf, hg⟩,
      mem_filter.mpr ⟨mem_univ _, hb⟩⟩
  have hB : ∀ w ∈ I, (univ.filter (BadW (adj w.1) w.2.1 w.2.2)).card ≤
      (2 * t + 1) ^ (2 * t) * 2 ^ (n * n - E) := by
    intro w hw
    obtain ⟨-, hok, hf, hg⟩ := mem_filter.mp hw
    rw [← Fintype.card_subtype]
    refine (card_badW (adj w.1) w.2.1 w.2.2 hf hg).trans (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left (hE _ _ _ hok hf hg) _)
  have hI : I.card ≤ n * (n ^ t * n ^ t) := by
    calc I.card ≤ (univ : Finset (W × ((Fin t → W) × (Fin t → W)))).card := card_filter_le _ _
      _ = _ := by simp [n, Fintype.card_prod, Fintype.card_fun]
  have h2 : 2 ^ (n * n) = 2 ^ (n * n - E) * 2 ^ E := by
    rw [← pow_add, Nat.sub_add_cancel hEn]
  have hcard := card_le_card hsub
  rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool] at hcard
  have := hcard.trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hB))
  rw [smul_eq_mul, h2] at this
  have hpos : 0 < 2 ^ (n * n - E) := by positivity
  have := this.trans (Nat.mul_le_mul_right _ hI)
  nlinarith

/-- The sparse line graph: keep `(u, v) ~ (v, w)` iff `K u v w`. -/
def sline (D : ODig) (K : D.V → D.V → D.V → Prop) : SimpleGraph D.line.V where
  Adj a b := (a.1.2 = b.1.1 ∧ K a.1.1 a.1.2 b.1.2) ∨ (b.1.2 = a.1.1 ∧ K b.1.1 b.1.2 a.1.2)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a h => by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact D.line.irr a h⟩

def soriL (D : ODig) (K : D.V → D.V → D.V → Prop) (o : D.V × D.V → Bool) : Digraph D.line.V where
  Adj a b := (a.1.2 = b.1.1 ∧ K a.1.1 a.1.2 b.1.2 ∧ o (a.1.1, b.1.2) = true) ∨
    (b.1.2 = a.1.1 ∧ K b.1.1 b.1.2 a.1.2 ∧ o (b.1.1, a.1.2) = false)

lemma soriL_isOrientation (D : ODig) (K : D.V → D.V → D.V → Prop) (o : D.V × D.V → Bool) :
    (soriL D K o).IsOrientation (sline D K) := by
  refine ⟨fun a b h => ?_, fun a b hab => ?_⟩
  · rcases h with ⟨h, hK, -⟩ | ⟨h, hK, -⟩
    · exact Or.inl ⟨h, hK⟩
    · exact Or.inr ⟨h, hK⟩
  · rcases hab with ⟨h, hK⟩ | ⟨h, hK⟩
    · have hne : b.1.2 ≠ a.1.1 := fun h2 => D.line.asym a b h h2
      rw [h] at hK
      have : (soriL D K o).Adj a b ↔ o (a.1.1, b.1.2) = true := by
        simp only [soriL, h, hne, hK, true_and, false_and, or_false]
      have h' : (soriL D K o).Adj b a ↔ o (a.1.1, b.1.2) = false := by
        simp only [soriL, h, hne, hK, true_and, false_and, false_or]
      rw [this, h']
      cases o (a.1.1, b.1.2) <;> simp
    · have hne : a.1.2 ≠ b.1.1 := fun h2 => D.line.asym b a h h2
      rw [h] at hK
      have : (soriL D K o).Adj a b ↔ o (b.1.1, a.1.2) = false := by
        simp only [soriL, h, hne, hK, true_and, false_and, false_or]
      have h' : (soriL D K o).Adj b a ↔ o (b.1.1, a.1.2) = true := by
        simp only [soriL, h, hne, hK, true_and, false_and, or_false]
      rw [this, h']
      cases o (b.1.1, a.1.2) <;> simp

/-- **Sparse base.** A good orientation on every dense grid forbids a colour frequent on both
sides of a vertex. -/
lemma base_nb_sparse (D : ODig) (K : D.V → D.V → D.V → Prop) {k t : ℕ} (o : D.V × D.V → Bool)
    (ho : ∀ v (f g : Fin t → D.V), ((∀ a, D.A (f a) v) ∧ ∀ c, D.A v (g c)) →
      Function.Injective f → Function.Injective g → ¬ BadW (fun u w => K u v w) f g o)
    (c : D.line.V → Fin k) (hc : ∀ i : Fin k, Erdos761.IsAcyclicOn (soriL D K o) {v | c v = i}) :
    ∀ v α, t ≤ (inS D c v α).card → ¬ t ≤ (outS D c v α).card := by
  intro v α hS hT
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hS
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hT
  let eS : Fin t ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let eT : Fin t ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  have hSm : ∀ x, (eS x : D.line.V).1.2 = v ∧ c (eS x) = α := fun x =>
    (mem_filter.mp (hSsub (eS x).2)).2
  have hTm : ∀ x, (eT x : D.line.V).1.1 = v ∧ c (eT x) = α := fun x =>
    (mem_filter.mp (hTsub (eT x).2)).2
  let f : Fin t → D.V := fun x => (eS x : D.line.V).1.1
  let g : Fin t → D.V := fun x => (eT x : D.line.V).1.2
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
  have hfA : ∀ a, D.A (f a) v := fun a => (hSm a).1 ▸ (eS a : D.line.V).2
  have hgA : ∀ b, D.A v (g b) := fun b => (hTm b).1 ▸ (eT b : D.line.V).2
  have hbad := ho v f g ⟨hfA, hgA⟩ hf hg
  simp only [BadW, not_forall, not_not] at hbad
  obtain ⟨x0, hcyc⟩ := hbad
  let φ : Fin t ⊕ Fin t → D.line.V
    | Sum.inl a => (eS a : D.line.V)
    | Sum.inr b => (eT b : D.line.V)
  have hφc : ∀ x, c (φ x) = α := by
    rintro (a | b)
    · exact (hSm a).2
    · exact (hTm b).2
  apply hc α (φ x0)
  refine Relation.TransGen.lift φ (fun x y hxy => ⟨hφc x, hφc y, ?_⟩) x0 x0 hcyc
  rcases x with a | b <;> rcases y with a' | b'
  · exact hxy.elim
  · obtain ⟨hK, hb⟩ := hxy
    have e1 : (eS a : D.line.V).1.2 = (eT b' : D.line.V).1.1 := (hSm a).1.trans (hTm b').1.symm
    refine Or.inl ⟨e1, ?_, hb⟩
    show K (f a) (eS a : D.line.V).1.2 (g b')
    rw [(hSm a).1]
    exact hK
  · obtain ⟨hK, hb⟩ := hxy
    have e1 : (eS a' : D.line.V).1.2 = (eT b : D.line.V).1.1 := (hSm a').1.trans (hTm b).1.symm
    refine Or.inr ⟨e1, ?_, hb⟩
    show K (f a') (eS a' : D.line.V).1.2 (g b)
    rw [(hSm a').1]
    exact hK
  · exact hxy.elim

open Classical in
/-- **Theorem B′ on the shift tower.** Sparsify the top level of the shift graph on
`(j + 2)`-tuples: keep `(u, v) ~ (v, w)` iff `K u v w`. If every `t × t` grid at every vertex keeps
at least `E` edges and the union bound holds, the graph is not `k`-dicolourable once
`n > F j (4^k) (2 k t)`. -/
theorem sparseGen_not_dicolorable (n j k t E : ℕ)
    (K : (shiftDig n j).V → (shiftDig n j).V → (shiftDig n j).V → Prop)
    (hdense : ∀ v (f g : Fin t → (shiftDig n j).V), (∀ a, (shiftDig n j).A (f a) v) →
      (∀ c, (shiftDig n j).A v (g c)) → Function.Injective f → Function.Injective g →
      E ≤ Fintype.card (PosW (fun u w => K u v w) f g))
    (hnum : Fintype.card (shiftDig n j).V * (Fintype.card (shiftDig n j).V ^ t *
      Fintype.card (shiftDig n j).V ^ t * (2 * t + 1) ^ (2 * t)) < 2 ^ E)
    (hn : F j (4 ^ k) (2 * k * t) < n) :
    ¬ Erdos761.Dicolorable (sline (shiftDig n j) K) k := by
  intro hdc
  obtain ⟨o, ho⟩ := exists_goodW (fun v u w => K u v w)
    (fun v f g => (∀ a, (shiftDig n j).A (f a) v) ∧ ∀ c, (shiftDig n j).A v (g c)) E
    (fun v f g hok hf hg => hdense v f g hok.1 hok.2 hf hg) hnum
  obtain ⟨c, hc⟩ := hdc _ (soriL_isOrientation _ K o)
  have hnb := base_nb_sparse (shiftDig n j) K o ho c hc
  have hst := typesStar (shiftDig n j) c t hnb
  have hb := star_bound n j _ _ _ hst
  rw [card_types, Fintype.card_fin] at hb
  omega

/-- Every 4-cycle of a sparse line graph of an acyclic oriented graph lies in one piece. -/
lemma oo_case (D : ODig) (K : D.V → D.V → D.V → Prop)
    (hK : ∀ v u u' w w', D.A u v → D.A u' v → D.A v w → D.A v w' → u ≠ u' → w ≠ w' →
      K u v w → K u v w' → K u' v w → K u' v w' → False)
    (x1 x2 y1 y2 : D.line.V) (hx : x1 ≠ x2) (hy : y1 ≠ y2)
    (e11 : x1.1.2 = y1.1.1) (e12 : x1.1.2 = y2.1.1) (e21 : x2.1.2 = y1.1.1)
    (e22 : x2.1.2 = y2.1.1) (k11 : K x1.1.1 x1.1.2 y1.1.2) (k12 : K x1.1.1 x1.1.2 y2.1.2)
    (k21 : K x2.1.1 x2.1.2 y1.1.2) (k22 : K x2.1.1 x2.1.2 y2.1.2) : False := by
  have hv : x2.1.2 = x1.1.2 := e21.trans e11.symm
  have hu : x1.1.1 ≠ x2.1.1 := fun h => hx (Subtype.ext (Prod.ext h hv.symm))
  have hw : y1.1.2 ≠ y2.1.2 := fun h => hy (Subtype.ext (Prod.ext (e11.symm.trans e12) h))
  rw [hv] at k21 k22
  have a2 : D.A x2.1.1 x1.1.2 := by rw [← hv]; exact x2.2
  have b1 : D.A x1.1.2 y1.1.2 := by rw [e11]; exact y1.2
  have b2 : D.A x1.1.2 y2.1.2 := by rw [e12]; exact y2.2
  exact hK x1.1.2 _ _ _ _ x1.2 a2 b1 b2 hu hw k11 k12 k21 k22

theorem sline_noC4 (D : ODig) (K : D.V → D.V → D.V → Prop) (φ : D.V → ℕ)
    (hφ : ∀ u w, D.A u w → φ u < φ w)
    (hK : ∀ v u u' w w', D.A u v → D.A u' v → D.A v w → D.A v w' → u ≠ u' → w ≠ w' →
      K u v w → K u v w' → K u' v w → K u' v w' → False)
    (x1 x2 y1 y2 : D.line.V) (hx : x1 ≠ x2) (hy : y1 ≠ y2)
    (h11 : (sline D K).Adj x1 y1) (h12 : (sline D K).Adj x1 y2)
    (h21 : (sline D K).Adj x2 y1) (h22 : (sline D K).Adj x2 y2) : False := by
  have p1 := hφ _ _ x1.2
  have p2 := hφ _ _ x2.2
  have p3 := hφ _ _ y1.2
  have p4 := hφ _ _ y2.2
  have nx : x1.1.1 ≠ x2.1.1 ∨ x1.1.2 ≠ x2.1.2 := by
    by_contra hc
    push Not at hc
    exact hx (Subtype.ext (Prod.ext hc.1 hc.2))
  have ny : y1.1.1 ≠ y2.1.1 ∨ y1.1.2 ≠ y2.1.2 := by
    by_contra hc
    push Not at hc
    exact hy (Subtype.ext (Prod.ext hc.1 hc.2))
  rcases h11 with ⟨e11, k11⟩ | ⟨e11, k11⟩ <;> rcases h12 with ⟨e12, k12⟩ | ⟨e12, k12⟩ <;>
    rcases h21 with ⟨e21, k21⟩ | ⟨e21, k21⟩ <;> rcases h22 with ⟨e22, k22⟩ | ⟨e22, k22⟩
  all_goals first
    | exact oo_case D K hK x1 x2 y1 y2 hx hy e11 e12 e21 e22 k11 k12 k21 k22
    | exact oo_case D K hK y1 y2 x1 x2 hy hx e11 e21 e12 e22 k11 k21 k12 k22
    | grind

/-- First and last coordinates of a vertex of the shift tower. -/
def fst {n j : ℕ} (u : (shiftDig n j).V) : Fin n := ((emb n j).1 u).1 0
def lst {n j : ℕ} (u : (shiftDig n j).V) : Fin n := ((emb n j).1 u).1 (Fin.last j)

lemma fst_lt {n j : ℕ} {u w : (shiftDig n j).V} (h : (shiftDig n j).A u w) :
    (fst u).val < (fst w).val :=
  R_lt (((emb n j).2 u w).mp h)

lemma in_det {n j : ℕ} {u u' v : (shiftDig n j).V} (h : (shiftDig n j).A u v)
    (h' : (shiftDig n j).A u' v) (he : fst u = fst u') : u = u' := by
  have r := ((emb n j).2 _ _).mp h
  have r' := ((emb n j).2 _ _).mp h'
  apply (emb n j).1.injective
  apply Subtype.ext
  funext i
  induction i using Fin.cases with
  | zero => exact he
  | succ i => rw [r.2 i, r'.2 i]

lemma out_det {n j : ℕ} {v w w' : (shiftDig n j).V} (h : (shiftDig n j).A v w)
    (h' : (shiftDig n j).A v w') (he : lst w = lst w') : w = w' := by
  have r := ((emb n j).2 _ _).mp h
  have r' := ((emb n j).2 _ _).mp h'
  apply (emb n j).1.injective
  apply Subtype.ext
  funext i
  induction i using Fin.lastCases with
  | last => exact he
  | cast i => rw [← r.2 i, ← r'.2 i]

/-- The affine rule on the shift tower: keep `(u, v) ~ (v, w)` iff the first coordinate of `u`
lies on the line given by the last coordinate of `w`. -/
def KT (p j : ℕ) [NeZero p] (u v w : (shiftDig (p * p) j).V) : Prop :=
  E761Sparse.Kaff p (fst u) (fst v) (lst w)

lemma KT_noC4 (p j : ℕ) [Fact p.Prime] : ∀ v u u' w w', (shiftDig (p * p) j).A u v →
    (shiftDig (p * p) j).A u' v → (shiftDig (p * p) j).A v w → (shiftDig (p * p) j).A v w' →
    u ≠ u' → w ≠ w' → KT p j u v w → KT p j u v w' → KT p j u' v w → KT p j u' v w' → False := by
  intro v u u' w w' hu hu' hw hw' huu hww h1 h2 h3 h4
  exact E761Sparse.Kaff_noC4 p (fst u) (fst u') (lst w) (lst w') _ _ _ _
    (fun h => huu (in_det hu hu' h)) (fun h => hww (out_det hw hw' h)) h1 h2 h3 h4

open Classical in
lemma KT_dense (p j : ℕ) [Fact p.Prime] {m s : ℕ} (hs1 : 1 ≤ s) (hs : p ^ 3 ≤ s ^ 2)
    (v : (shiftDig (p * p) j).V) (f g : Fin (m * s) → (shiftDig (p * p) j).V)
    (hfA : ∀ a, (shiftDig (p * p) j).A (f a) v) (hgA : ∀ c, (shiftDig (p * p) j).A v (g c))
    (hf : Function.Injective f) (hg : Function.Injective g) :
    m * (m * s - s) ≤ Fintype.card (PosW (fun u w => KT p j u v w) f g) := by
  have hf' : Function.Injective (fun a => fst (f a)) := fun a b h =>
    hf (in_det (hfA a) (hfA b) h)
  have hg' : Function.Injective (fun c => lst (g c)) := fun a b h =>
    hg (out_det (hgA a) (hgA b) h)
  have := E761Sparse.aff_dense p hs1 hs (fst v) _ _ hf' hg'
  exact this.trans (le_of_eq (Fintype.card_congr (Equiv.refl _)))

lemma G_pos : ∀ j c, 1 ≤ c → 1 ≤ G j c
  | 0, c, hc => by simp only [G]; omega
  | j + 1, c, hc => by
    simp only [G]
    exact Nat.mul_pos (G_pos j _ (Nat.one_le_pow _ _ (by norm_num))) (by omega)

lemma expJ (a J t M : ℕ) (hM : 2 * ((4 * a + 2) * J) + (8 * a + 8) + 1 ≤ M)
    (ht : (4 * a + 2) * J < t) :
    (4 * a + 2) * J + ((4 * a + 2) * J * t + (4 * a + 2) * J * t + (4 * a + 4) * (2 * t)) <
      M * t := by
  have := Nat.mul_le_mul_right t hM
  nlinarith

lemma arith_hnumJ (a X p J W : ℕ) (hXd : X = 2 ^ a) (hhi : p ≤ 2 * (X * X))
    (hmX : (16 * a + 14) * J ≤ X) (hp : 1 ≤ p) (hJ : 1 ≤ J) (hW : W ≤ (p * p) ^ J) :
    W * (W ^ ((16 * a + 14) * J * (p * (2 * X))) * W ^ ((16 * a + 14) * J * (p * (2 * X))) *
      (2 * ((16 * a + 14) * J * (p * (2 * X))) + 1) ^ (2 * ((16 * a + 14) * J * (p * (2 * X))))) <
      2 ^ ((16 * a + 14) * J * ((16 * a + 14) * J * (p * (2 * X)) - p * (2 * X))) := by
  have hX1 : 1 ≤ X := by rw [hXd]; exact Nat.one_le_two_pow
  have hB : 2 ^ (4 * a + 2) = 4 * (X * X * (X * X)) := by
    rw [hXd, pow_add, pow_mul']; ring
  have hB' : 2 ^ (4 * a + 4) = 16 * (X * X * (X * X)) := by
    rw [hXd, pow_add, pow_mul']; ring
  have hpp : p * p ≤ 2 ^ (4 * a + 2) := by rw [hB]; nlinarith
  have hWA : W ≤ 2 ^ ((4 * a + 2) * J) := by
    rw [pow_mul]; exact hW.trans (Nat.pow_le_pow_left hpp J)
  have htB : (16 * a + 14) * J * (p * (2 * X)) ≤ 2 ^ (4 * a + 2) := by
    rw [hB]
    have : (16 * a + 14) * J * (p * (2 * X)) ≤ X * (2 * (X * X) * (2 * X)) :=
      Nat.mul_le_mul hmX (Nat.mul_le_mul_right _ hhi)
    nlinarith
  have hs1 : 1 ≤ p * (2 * X) := Nat.mul_pos hp (by omega)
  have hE : (16 * a + 14) * J * ((16 * a + 14) * J * (p * (2 * X)) - p * (2 * X)) =
      ((16 * a + 14) * J - 1) * ((16 * a + 14) * J * (p * (2 * X))) := by
    have hm1 : 1 ≤ (16 * a + 14) * J := Nat.mul_pos (by omega) hJ
    obtain ⟨m', hm'⟩ : ∃ m', (16 * a + 14) * J = m' + 1 := ⟨_, (Nat.sub_add_cancel hm1).symm⟩
    rw [hm', Nat.add_sub_cancel]
    have : (m' + 1) * (p * (2 * X)) - p * (2 * X) = m' * (p * (2 * X)) := by
      rw [add_mul, one_mul, Nat.add_sub_cancel]
    rw [this]; ring
  have hM : 2 * ((4 * a + 2) * J) + (8 * a + 8) + 1 ≤ (16 * a + 14) * J - 1 := by
    have : (8 * a + 10) * 1 ≤ (8 * a + 10) * J := Nat.mul_le_mul_left _ hJ
    have e : (16 * a + 14) * J = 2 * ((4 * a + 2) * J) + (8 * a + 10) * J := by ring
    omega
  have ht : (4 * a + 2) * J < (16 * a + 14) * J * (p * (2 * X)) := by
    have : (4 * a + 2) * J < (16 * a + 14) * J := Nat.mul_lt_mul_of_pos_right (by omega) hJ
    exact lt_of_lt_of_le this (Nat.le_mul_of_pos_right _ hs1)
  rw [hE]
  generalize (16 * a + 14) * J * (p * (2 * X)) = t at *
  generalize (16 * a + 14) * J - 1 = M at *
  have h2t : 2 * t + 1 ≤ 2 ^ (4 * a + 4) := by
    rw [hB] at htB
    rw [hB']
    have : 1 ≤ X * X * (X * X) := Nat.mul_pos (Nat.mul_pos hX1 hX1) (Nat.mul_pos hX1 hX1)
    omega
  calc _ ≤ 2 ^ ((4 * a + 2) * J) * ((2 ^ ((4 * a + 2) * J)) ^ t * (2 ^ ((4 * a + 2) * J)) ^ t *
        (2 ^ (4 * a + 4)) ^ (2 * t)) := by gcongr
    _ = 2 ^ ((4 * a + 2) * J + ((4 * a + 2) * J * t + (4 * a + 2) * J * t +
          (4 * a + 4) * (2 * t))) := by
        simp only [← pow_mul, ← pow_add]
    _ < 2 ^ (M * t) := Nat.pow_lt_pow_right (by norm_num) (expJ a J t M hM ht)

lemma arith_hnJ (g k a X p J : ℕ) (hQ : 2 * (g * (2 * k + 1)) * ((16 * a + 14) * J) ≤ X)
    (hlo : X * X < p) (hp : 1 ≤ p) (hX1 : 1 ≤ X) (hJ : 1 ≤ J) :
    g * (2 * k * ((16 * a + 14) * J * (p * (2 * X))) + 1) < p * p := by
  have ht : 1 ≤ (16 * a + 14) * J * (p * (2 * X)) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hJ) (Nat.mul_pos hp (by omega))
  generalize hT : (16 * a + 14) * J * (p * (2 * X)) = t at ht
  have e1 : g * (2 * k * t + 1) ≤ g * (2 * k + 1) * t := by nlinarith
  have e2 : g * (2 * k + 1) * t = (2 * (g * (2 * k + 1)) * ((16 * a + 14) * J)) * X * p := by
    rw [← hT]; ring
  have e3 : (2 * (g * (2 * k + 1)) * ((16 * a + 14) * J)) * X * p ≤ X * X * p :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ)
  have e4 : X * X * p < p * p := Nat.mul_lt_mul_of_pos_right hlo (by omega)
  omega

/-- **Explicit sparse shift graphs on `(j + 2)`-tuples.** For every `j` and `k`: a subgraph of the
shift graph on `(j + 2)`-tuples with no 4-cycle that is not `k`-dicolourable. -/
theorem affineGen_not_dicolorable (j k : ℕ) :
    ∃ (n : ℕ) (K : (shiftDig n j).V → (shiftDig n j).V → (shiftDig n j).V → Prop),
      (∀ x1 x2 y1 y2, x1 ≠ x2 → y1 ≠ y2 → (sline (shiftDig n j) K).Adj x1 y1 →
        (sline (shiftDig n j) K).Adj x1 y2 → (sline (shiftDig n j) K).Adj x2 y1 →
        (sline (shiftDig n j) K).Adj x2 y2 → False) ∧
      ¬ Erdos761.Dicolorable (sline (shiftDig n j) K) k := by
  obtain ⟨g, hg⟩ : ∃ g, g = G j (4 ^ k) := ⟨_, rfl⟩
  obtain ⟨J, hJd⟩ : ∃ J, J = 2 ^ j := ⟨_, rfl⟩
  have hJ : 1 ≤ J := by rw [hJd]; exact Nat.one_le_two_pow
  obtain ⟨a, ha⟩ : ∃ a, a = 60 * (g * (2 * k + 1) * J) + 5 := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = 2 ^ a := ⟨_, rfl⟩
  have hX : a * a < X := hXd ▸ E761GenShift.sq_lt_two_pow a (by omega)
  have hX1 : 1 ≤ X := by rw [hXd]; exact Nat.one_le_two_pow
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4 ^ a) (by positivity)
  have := Fact.mk hp
  have h4 : 4 ^ a = X * X := by rw [hXd, ← mul_pow]; norm_num
  rw [h4] at hlo hhi
  have hc : 1 ≤ g * (2 * k + 1) := Nat.mul_pos (hg ▸ G_pos j _ (Nat.one_le_pow _ _ (by norm_num))) (by omega)
  obtain ⟨c, hcd⟩ : ∃ c, c = g * (2 * k + 1) := ⟨_, rfl⟩
  rw [← hcd] at hc ha
  have hcJ : 1 ≤ c * J := Nat.mul_pos hc hJ
  have hQ : 2 * c * ((16 * a + 14) * J) ≤ X := by
    have e1 : 16 * a + 14 ≤ 30 * a := by omega
    have e2 : 2 * c * ((16 * a + 14) * J) ≤ 60 * (c * J) * a := by
      calc 2 * c * ((16 * a + 14) * J) ≤ 2 * c * (30 * a * J) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ e1)
        _ = 60 * (c * J) * a := by ring
    have e3 : 60 * (c * J) * a < a * a := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    omega
  have hmX : (16 * a + 14) * J ≤ X := by
    have : (16 * a + 14) * J ≤ 2 * c * ((16 * a + 14) * J) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hs1 : 1 ≤ p * (2 * X) := Nat.mul_pos hp1 (by omega)
  refine ⟨p * p, KT p j, fun x1 x2 y1 y2 => sline_noC4 _ _ (fun u => (fst u).val)
    (fun u w h => fst_lt h) (KT_noC4 p j) x1 x2 y1 y2, ?_⟩
  refine sparseGen_not_dicolorable (p * p) j k ((16 * a + 14) * J * (p * (2 * X)))
    ((16 * a + 14) * J * ((16 * a + 14) * J * (p * (2 * X)) - p * (2 * X))) (KT p j)
    (fun v f g hfA hgA hf hg => KT_dense p j hs1 (E761Sparse.arith_hs p X hhi) v f g hfA hgA hf hg)
    (arith_hnumJ a X p J _ hXd hhi hmX hp1 hJ (hJd ▸ card_shift (p * p) j)) ?_
  calc F j (4 ^ k) (2 * k * ((16 * a + 14) * J * (p * (2 * X)))) ≤
        G j (4 ^ k) * (2 * k * ((16 * a + 14) * J * (p * (2 * X))) + 1) := F_le _ _ _
    _ < p * p := by rw [← hg]; exact arith_hnJ g k a X p J (hcd ▸ hQ) hlo hp1 hX1 hJ

/-- **Explicit 4-cycle-free subgraphs of every shift graph with unbounded dichromatic number.** -/
theorem affineGen_dichromatic (j k : ℕ) :
    ∃ (n : ℕ) (K : (shiftDig n j).V → (shiftDig n j).V → (shiftDig n j).V → Prop),
      (∀ x1 x2 y1 y2, x1 ≠ x2 → y1 ≠ y2 → (sline (shiftDig n j) K).Adj x1 y1 →
        (sline (shiftDig n j) K).Adj x1 y2 → (sline (shiftDig n j) K).Adj x2 y1 →
        (sline (shiftDig n j) K).Adj x2 y2 → False) ∧
      ((k + 1 : ℕ) : ℕ∞) ≤ Erdos761.dichromaticNumber (sline (shiftDig n j) K) := by
  obtain ⟨n, K, hC4, hn⟩ := affineGen_not_dicolorable j k
  refine ⟨n, K, hC4, le_iInf₂ fun i hi => ?_⟩
  have : k + 1 ≤ i := by
    by_contra hlt
    exact hn (E761GenShift.dicolorable_mono (by omega) hi)
  exact_mod_cast this

end E761SparseGen
