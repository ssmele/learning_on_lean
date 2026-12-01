import Mathlib

/-!
# Korsky, Lemma 3.2

If the subset sums of a sequence `x` miss a residue modulo `q`, then some `d > 1` dividing `q` divides all
but at most `d - 2` terms. Proof: let `S` be the set of subset sums in `ZMod q` and `H` its stabiliser.
In the quotient by `H`, each term outside `H` strictly enlarges the image of the partial subset sums,
which never fills the quotient; so at most `[G : H] - 2` terms lie outside `H`, and `H ⊆ dℤ / qℤ` with
`d = [G : H]`.
-/

open Finset

namespace E876

variable (x : ℕ → ℕ) (q : ℕ)

/-- Subset sums of `x 0, …, x (N-1)` modulo `q`. -/
noncomputable def sums (N : ℕ) : Finset (ZMod q) :=
  (range N).powerset.image fun T ↦ ((∑ i ∈ T, x i : ℕ) : ZMod q)

variable {x q}

lemma zero_mem_sums (N : ℕ) : (0 : ZMod q) ∈ sums x q N :=
  mem_image.mpr ⟨∅, empty_mem_powerset _, by simp⟩

lemma sums_mono : Monotone (sums x q) := by
  intro M N hMN
  apply image_subset_image
  exact powerset_mono.mpr (range_subset_range.mpr hMN)

lemma sums_succ (N : ℕ) [DecidableEq (ZMod q)] :
    sums x q (N + 1) = sums x q N ∪ (sums x q N).image (· + (x N : ZMod q)) := by
  ext g
  simp only [sums, mem_union, mem_image, mem_powerset, range_add_one]
  constructor
  · rintro ⟨T, hT, rfl⟩
    by_cases hN : N ∈ T
    · right
      refine ⟨_, ⟨T.erase N, ?_, rfl⟩, ?_⟩
      · intro i hi
        have := hT (mem_of_mem_erase hi)
        rw [mem_insert] at this
        rcases this with rfl | h
        · simp at hi
        · exact h
      · rw [← sum_erase_add _ _ hN]; push_cast; ring
    · left
      refine ⟨T, ?_, rfl⟩
      intro i hi
      have := hT hi
      rw [mem_insert] at this
      rcases this with rfl | h
      · exact absurd hi hN
      · exact h
  · rintro (⟨T, hT, rfl⟩ | ⟨_, ⟨T, hT, rfl⟩, rfl⟩)
    · exact ⟨T, hT.trans (subset_insert _ _), rfl⟩
    · refine ⟨insert N T, insert_subset_insert _ hT, ?_⟩
      have hN : N ∉ T := fun h ↦ by simpa using hT h
      rw [sum_insert hN]; push_cast; ring

/-- The partial subset sums stabilise. -/
lemma sums_eventually_const [NeZero q] : ∃ N₀, ∀ N, N₀ ≤ N → sums x q N = sums x q N₀ := by
  classical
  -- the cardinalities are bounded by `q`, so a maximum is attained
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ N, #(sums x q N) ≤ #(sums x q N₀) := by
    have hb : ∀ N, #(sums x q N) ≤ q := fun N ↦ by
      simpa [ZMod.card] using card_le_univ (sums x q N)
    let S := Set.range fun N ↦ #(sums x q N)
    have hS : BddAbove S := ⟨q, by rintro _ ⟨N, rfl⟩; exact hb N⟩
    obtain ⟨N₀, hN₀⟩ := Nat.sSup_mem (Set.range_nonempty _) hS
    exact ⟨N₀, fun N ↦ (le_csSup hS ⟨N, rfl⟩).trans_eq hN₀.symm⟩
  refine ⟨N₀, fun N hN ↦ (eq_of_subset_of_card_le (sums_mono hN) (hN₀ N)).symm⟩

theorem lemma_3_2 [NeZero q] (c : ZMod q) (hc : ∀ T : Finset ℕ, ((∑ i ∈ T, x i : ℕ) : ZMod q) ≠ c) :
    ∃ d, 1 < d ∧ d ∣ q ∧ ∃ E : Finset ℕ, #E + 2 ≤ d ∧ ∀ i, ¬ d ∣ x i → i ∈ E := by
  classical
  obtain ⟨N₀, hN₀⟩ := sums_eventually_const (x := x) (q := q)
  set S := sums x q N₀ with hSdef
  have hSall : ∀ T : Finset ℕ, ((∑ i ∈ T, x i : ℕ) : ZMod q) ∈ S := by
    intro T
    have := hN₀ (max N₀ (T.sup id + 1)) (le_max_left _ _)
    rw [← this]
    refine mem_image.mpr ⟨T, mem_powerset.mpr fun i hi ↦ ?_, rfl⟩
    have : i ≤ T.sup id := le_sup (f := id) hi
    simp only [mem_range]; omega
  have hcS : c ∉ S := by
    intro h
    obtain ⟨T, -, hT⟩ := mem_image.mp h
    exact hc T hT
  -- the stabiliser of `S`
  have hinv : ∀ h : ZMod q, (∀ s ∈ S, s + h ∈ S) → ∀ s ∈ S, s - h ∈ S := by
    intro h hh s hs
    -- translation by `h` permutes `S`
    have hbij : S.image (· + h) = S :=
      eq_of_subset_of_card_le (fun y hy ↦ by obtain ⟨s, hs, rfl⟩ := mem_image.mp hy; exact hh s hs)
        (card_image_of_injective _ (add_left_injective h)).ge
    rw [← hbij] at hs
    obtain ⟨t, ht, hts⟩ := mem_image.mp hs
    rw [← hts]; simpa using ht
  let H : AddSubgroup (ZMod q) :=
    { carrier := {h | ∀ s ∈ S, s + h ∈ S}
      add_mem' := fun ha hb s hs ↦ by rw [← add_assoc]; exact hb _ (ha s hs)
      zero_mem' := fun s hs ↦ by simpa using hs
      neg_mem' := fun {h} hh s hs ↦ by rw [← sub_eq_add_neg]; exact hinv h hh s hs }
  have hmemH : ∀ h, h ∈ H ↔ ∀ s ∈ S, s + h ∈ S := fun _ ↦ Iff.rfl
  have hHtop : H ≠ ⊤ := by
    intro htop
    have : (0 : ZMod q) + c ∈ S := (hmemH c).mp (htop ▸ AddSubgroup.mem_top c) 0
      (by rw [hSdef]; exact zero_mem_sums N₀)
    simp at this; exact hcS this
  set d := H.index with hd
  have hd1 : 1 < d := AddSubgroup.one_lt_index_of_ne_top hHtop
  have hcard : Nat.card H * d = q := by rw [hd, AddSubgroup.card_mul_index, Nat.card_zmod]
  have hdq : d ∣ q := Dvd.intro_left _ hcard
  -- elements of `H` are multiples of `d`
  have hHdvd : ∀ n : ℕ, (n : ZMod q) ∈ H → d ∣ n := by
    intro n hn
    have h2 : ((Fintype.card H • (⟨(n : ZMod q), hn⟩ : H) : H) : ZMod q) = 0 := by
      rw [card_nsmul_eq_zero]; rfl
    rw [AddSubgroup.coe_nsmul, nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
      ← Nat.card_eq_fintype_card] at h2
    have h3 : Nat.card H * d ∣ Nat.card H * n := (congrArg (· ∣ Nat.card H * n) hcard).mpr h2
    have hpos : 0 < Nat.card H := Nat.card_pos
    exact (Nat.mul_dvd_mul_iff_left hpos).mp h3
  -- the image of the partial sums in the quotient
  obtain ⟨π, hπ⟩ : ∃ π : ZMod q →+ ZMod q ⧸ H, π = QuotientAddGroup.mk' H := ⟨_, rfl⟩
  have hker : ∀ g, π g = 0 ↔ g ∈ H := fun g ↦ by
    rw [hπ]; exact QuotientAddGroup.eq_zero_iff g
  obtain ⟨U, hU⟩ : ∃ U : ℕ → Finset (ZMod q ⧸ H), ∀ N, U N = (sums x q N).image π :=
    ⟨_, fun _ ↦ rfl⟩
  have hUsucc : ∀ N, U (N + 1) = U N ∪ (U N).image (· + π (x N)) := by
    intro N
    simp only [hU, sums_succ, image_union, image_image]
    congr 1
    apply image_congr
    intro g _
    simp [Function.comp, map_add]
  -- `S` is a union of cosets
  have hSH : ∀ g, π g ∈ U N₀ → g ∈ S := by
    intro g hg
    rw [hU] at hg
    obtain ⟨s, hs, hsg⟩ := mem_image.mp hg
    have : g - s ∈ H := by
      rw [← hker, map_sub, hsg, sub_self]
    have := (hmemH _).mp this s hs
    simpa using this
  -- a term outside `H` enlarges `U`
  have hgrow : ∀ N, ((x N : ℕ) : ZMod q) ∉ H → #(U N) < #(U (N + 1)) := by
    intro N hN
    apply card_lt_card
    rw [hUsucc]
    refine ssubset_of_subset_of_ne subset_union_left fun heq ↦ hN ?_
    have hclosed : (U N).image (· + π (x N)) ⊆ U N := by
      intro y hy
      have h' : y ∈ U N ∪ (U N).image (· + π (x N)) := mem_union_right _ hy
      rwa [← heq] at h'
    -- invariance propagates to every later `U M`
    have hprop : ∀ M, N ≤ M → ∀ u ∈ U M, u + π (x N) ∈ U M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => intro u hu; exact hclosed (mem_image_of_mem _ hu)
      | succ M _ ih =>
        intro u hu
        rw [hUsucc] at hu ⊢
        rcases mem_union.mp hu with hu | hu
        · exact mem_union_left _ (ih u hu)
        · obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
          refine mem_union_right _ (mem_image.mpr ⟨v + π (x N), ih v hv, ?_⟩)
          abel
    rw [hmemH]
    intro s hs
    apply hSH
    have hsU : π s ∈ U (max N N₀) := by
      rw [hU, hN₀ _ (le_max_right _ _)]
      exact mem_image_of_mem _ hs
    have := hprop _ (le_max_left _ _) _ hsU
    rw [hU, hN₀ _ (le_max_right _ _)] at this
    rw [hU, ← hSdef, map_add]
    exact this
  -- every growth step happens before `N₀`
  have hbefore : ∀ N, ¬ d ∣ x N → N < N₀ := by
    intro N hN
    by_contra hle
    push_neg at hle
    have h := hgrow N fun hH ↦ hN (hHdvd _ hH)
    have e1 : U N = U N₀ := by rw [hU, hU, hN₀ N hle]
    have e2 : U (N + 1) = U N₀ := by rw [hU, hU, hN₀ (N + 1) (by omega)]
    rw [e1, e2] at h
    exact lt_irrefl _ h
  -- counting
  let E := (range N₀).filter fun i ↦ ((x i : ℕ) : ZMod q) ∉ H
  have hcount : ∀ N, #((range N).filter fun i ↦ ((x i : ℕ) : ZMod q) ∉ H) + 1 ≤ #(U N) := by
    intro N
    induction N with
    | zero =>
      simp only [range_zero, filter_empty, card_empty, zero_add, hU]
      exact card_pos.mpr ⟨_, mem_image_of_mem _ (zero_mem_sums 0)⟩
    | succ N ih =>
      by_cases hN : ((x N : ℕ) : ZMod q) ∉ H
      · have h1 : (range (N + 1)).filter (fun i ↦ ((x i : ℕ) : ZMod q) ∉ H) =
            insert N ((range N).filter fun i ↦ ((x i : ℕ) : ZMod q) ∉ H) := by
          rw [range_add_one, filter_insert, if_pos hN]
        rw [h1, card_insert_of_notMem (by simp)]
        have := hgrow N hN
        omega
      · have h1 : (range (N + 1)).filter (fun i ↦ ((x i : ℕ) : ZMod q) ∉ H) =
            (range N).filter fun i ↦ ((x i : ℕ) : ZMod q) ∉ H := by
          rw [range_add_one, filter_insert, if_neg hN]
        rw [h1]
        have : #(U N) ≤ #(U (N + 1)) := card_le_card (by rw [hUsucc]; exact subset_union_left)
        omega
  have hUlt : #(U N₀) + 1 ≤ d := by
    have hne : U N₀ ≠ univ := by
      intro h
      have : π c ∈ U N₀ := h ▸ mem_univ _
      exact hcS (hSH c this)
    have := card_lt_card (ssubset_univ_iff.mpr hne)
    rw [card_univ, ← Nat.card_eq_fintype_card, ← AddSubgroup.index_eq_card] at this
    omega
  refine ⟨d, hd1, hdq, E, ?_, fun i hi ↦ ?_⟩
  · have := hcount N₀
    simp only [E]
    omega
  · simp only [E, mem_filter, mem_range]
    exact ⟨hbefore i hi, fun hH ↦ hi (hHdvd _ hH)⟩

end E876
