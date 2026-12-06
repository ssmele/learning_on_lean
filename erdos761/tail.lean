
/-- Every proper colouring is a cocolouring: `ζ(G) ≤ χ(G)`. -/
lemma cochromatic_le_chromatic {V : Type*} (G : SimpleGraph V) :
    G.cochromaticNumber ≤ G.chromaticNumber := by
  unfold SimpleGraph.cochromaticNumber SimpleGraph.chromaticNumber
  refine le_iInf₂ fun n hn => iInf₂_le n ?_
  obtain ⟨c⟩ := hn
  refine ⟨c, fun i => Or.inl ?_⟩
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [SimpleGraph.comap_adj, SimpleGraph.bot_adj, iff_false]
  intro hab
  exact c.valid hab (ha.trans hb.symm)

/-- The subgraph `⊤` is a copy of `G`, so it has the same lower bounds on `δ`. -/
lemma dichromatic_top {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (h : (k : ℕ∞) ≤ Erdos761.dichromaticNumber G) :
    (k : ℕ∞) ≤ Erdos761.dichromaticNumber (⊤ : G.Subgraph).coe := by
  let e : (⊤ : G.Subgraph).verts ≃ V := Equiv.Set.univ V
  have h1 : (⊤ : G.Subgraph).coe = G.comap e := by
    ext a b
    simp [e, SimpleGraph.comap_adj]
  have h2 : (G.comap e).comap e.symm = G := by
    ext a b
    simp [SimpleGraph.comap_adj]
  rw [h1]
  apply dichromatic_of_comap (G.comap e) e.symm
  rw [h2]
  exact h

theorem main : H1 → H2 → type_of% @Erdos761.erdos_761.parts.ii := by
  intro h1 h2 k
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree (3 ^ (2 * k)) →
      (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ Erdos761.dichromaticNumber G := by
    by_cases hk3 : k ≤ 3
    · obtain ⟨m, hm⟩ := h1 (3 ^ (2 * k))
      exact ⟨m, fun n G hG hχ => le_trans (by exact_mod_cast hk3) (hm n G hG hχ)⟩
    · exact h2 k (by omega) (3 ^ (2 * k))
  refine ⟨m, fun V _ G hζ => ⟨⊤, dichromatic_top G ?_⟩⟩
  have hχ : (m : ℕ∞) ≤ G.chromaticNumber := hζ.trans (cochromatic_le_chromatic G)
  by_cases hfree : G.CliqueFree (3 ^ (2 * k))
  · let e : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
    apply dichromatic_of_comap G e
    refine hm _ (G.comap e) ?_ ?_
    · exact hfree.comap ⟨(SimpleGraph.Embedding.comap e.toEmbedding G).toCopy⟩
    · let f : G →g G.comap e := ⟨e.symm, fun {u v} huv => by simpa [SimpleGraph.comap_adj] using huv⟩
      exact hχ.trans (SimpleGraph.chromaticNumber_mono_of_hom f)
  · obtain ⟨e, he, hadj⟩ := exists_clique_map G (2 * k) hfree
    unfold Erdos761.dichromaticNumber
    refine le_iInf₂ fun j hj => ?_
    have hkj : k ≤ j := by
      by_contra hlt
      push Not at hlt
      exact clique_not_dicolorable G (2 * k) j e he hadj
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ hlt.le) (pow_bound k)) hj
    exact_mod_cast hkj

end OMA.R_Erdos761_erdos_761_parts_ii_R1
