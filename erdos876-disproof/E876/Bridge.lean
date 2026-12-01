import E876.Blair254

/-!
# Bergelson–Simmons, Claims 2.13–2.14: the correction group from irrational divergence

`LocalCassels.TorusCorrectionGroup.exists_closed_torus_correction_group` (Erdős 254) assumes phase
divergence at every `θ ∈ (0, 1)`. Korsky's set `C'` only diverges at irrational phases, but its subset
sums cover every residue class. Following Bergelson–Simmons, `G = tailLimit C (n • a)` is a closed
subgroup; every character killing `G` has rational phase at `a` (otherwise its image of `G` would be the
whole circle), so some `m ≥ 1` has `m • a ∈ G`; and `H = G + ⟨a⟩` is a closed subgroup on which
corrections are dense, using residue coverage modulo `m` for the coset and tails for `G`.
-/

open Filter Topology Finset
open LocalCassels LocalCassels.PiecewiseAssembly LocalCassels.TailSemigroup
open LocalCassels.CompactSemigroup LocalCassels.TorusCharacterSeparation LocalCassels.TorusOrbit
open LocalCassels.CircleDensity

namespace E876

noncomputable section

variable {d : Type*} [Fintype d]

/-- A point lying in the closure of every tail image under a continuous character has a preimage in the
tail limit. -/
lemma exists_tailLimit_preimage (A : Set ℕ) (seq : ℕ → UnitAddTorus d)
    (C : UnitAddTorus d →ₜ+ UnitAddCircle) (y : UnitAddCircle)
    (hy : ∀ K, y ∈ closure (C '' tailSubsetSums A seq K)) :
    ∃ x ∈ tailLimit A seq, C x = y := by
  let E : Set (UnitAddTorus d) := {x | C x = y}
  have hE : IsClosed E := isClosed_eq C.continuous_toFun continuous_const
  let Kset : ℕ → Set (UnitAddTorus d) := fun K ↦ closure (tailSubsetSums A seq K) ∩ E
  have hKn : ∀ K, (Kset K).Nonempty := by
    intro K
    have hcompact : IsCompact (closure (tailSubsetSums A seq K)) := isClosed_closure.isCompact
    have hsub : closure (C '' tailSubsetSums A seq K) ⊆ C '' closure (tailSubsetSums A seq K) :=
      closure_minimal (Set.image_mono subset_closure) (hcompact.image C.continuous_toFun).isClosed
    obtain ⟨x, hx, hxC⟩ := hsub (hy K)
    exact ⟨x, hx, hxC⟩
  have hKclosed : ∀ K, IsClosed (Kset K) := fun K ↦ isClosed_closure.inter hE
  have hKdir : Directed (fun X Y : Set (UnitAddTorus d) ↦ X ⊇ Y) Kset := by
    intro K L
    refine ⟨max K L, fun x hx ↦ ⟨closure_mono (tailSubsetSums_mono_cutoff A seq
      (le_max_left K L)) hx.1, hx.2⟩, fun x hx ↦ ⟨closure_mono (tailSubsetSums_mono_cutoff A seq
      (le_max_right K L)) hx.1, hx.2⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    Kset hKdir hKn (fun K ↦ (hKclosed K).isCompact) hKclosed
  refine ⟨x, ?_, (Set.mem_iInter.mp hx 0).2⟩
  rw [tailLimit, Set.mem_iInter]
  exact fun K ↦ (Set.mem_iInter.mp hx K).1

/-- `torusChar` of an orbit sum is the matching scalar phase sum. -/
lemma torusChar_orbit_sum (k : d → ℤ) (α : d → ℝ) (s : Finset ℕ) :
    torusChar k (∑ n ∈ s, n • (fun i ↦ (α i : UnitAddCircle))) =
      ∑ n ∈ s, (((∑ i, (k i : ℝ) * α i) * (n : ℝ) : ℝ) : UnitAddCircle) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_nsmul, torusChar_phase, ← AddCircle.coe_nsmul]
  congr 1
  simp [nsmul_eq_mul, mul_comm]

lemma torusChar_apply (k : d → ℤ) (y : UnitAddTorus d) : torusChar k y = ∑ i, k i • y i := rfl

lemma torusChar_add_left (k k' : d → ℤ) (y : UnitAddTorus d) :
    torusChar (k + k') y = torusChar k y + torusChar k' y := by
  simp only [torusChar_apply, Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

lemma torusChar_zsmul_left (c : ℤ) (k : d → ℤ) (y : UnitAddTorus d) :
    torusChar (c • k) y = c • torusChar k y := by
  simp only [torusChar_apply, Pi.smul_apply, smul_eq_mul, mul_zsmul, Finset.smul_sum]

lemma torusChar_zero_left (y : UnitAddTorus d) : torusChar (0 : d → ℤ) y = 0 := by
  simp [torusChar_apply]

/-- A rational real has a positive multiple that vanishes on the circle. -/
lemma exists_nsmul_coe_eq_zero_of_not_irrational {θ : ℝ} (h : ¬ Irrational θ) :
    ∃ m : ℕ, 0 < m ∧ m • (θ : UnitAddCircle) = 0 := by
  unfold Irrational at h
  push_neg at h
  obtain ⟨q, rfl⟩ := h
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  have : ((q.den : ℕ) : ℝ) * (q : ℝ) = ((q.num : ℤ) : ℝ) := by
    rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
  rw [this]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨q.num, by simp⟩

lemma half_ne_zero_circle : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  simp at hn
  have : (n : ℝ) * 2 = 1 := by linarith [hn]
  have h2 : (n * 2 : ℤ) = 1 := by exact_mod_cast this
  omega

/-- Bergelson–Simmons, Claim 2.13: a character killing the tail limit has rational phase. -/
lemma not_irrational_of_kills (C : Set ℕ)
    (hirr : ∀ θ : ℝ, Irrational θ → Tendsto (phasePartialSum C θ) atTop atTop)
    (α : d → ℝ) (k : d → ℤ)
    (hk : ∀ x ∈ tailLimit C (fun n ↦ n • (fun i ↦ (α i : UnitAddCircle))), torusChar k x = 0) :
    ¬ Irrational (∑ i, (k i : ℝ) * α i) := by
  intro hφ
  set φ := ∑ i, (k i : ℝ) * α i with hφdef
  have huniv := tailLimit_eq_univ_of_all_multiples_diverge C φ
    (fun q hq ↦ hirr _ (hφ.natCast_mul (by omega)))
  have hy : ∀ K, ((1 / 2 : ℝ) : UnitAddCircle) ∈
      closure (torusChar k '' tailSubsetSums C (fun n ↦ n • (fun i ↦ (α i : UnitAddCircle))) K) := by
    intro K
    have hmem : ((1 / 2 : ℝ) : UnitAddCircle) ∈
        tailLimit C (fun n ↦ ((φ * (n : ℝ) : ℝ) : UnitAddCircle)) := by
      rw [huniv]; trivial
    rw [tailLimit, Set.mem_iInter] at hmem
    refine closure_mono ?_ (hmem K)
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, torusChar_orbit_sum k α s⟩
  obtain ⟨x, hx, hxy⟩ := exists_tailLimit_preimage C _ (torusChar k) _ hy
  exact half_ne_zero_circle (hxy ▸ hk x hx)

/-- Bergelson–Simmons, Claim 2.14: some positive multiple of `a` lies in the tail limit. -/
theorem exists_multiple_mem (C : Set ℕ)
    (hirr : ∀ θ : ℝ, Irrational θ → Tendsto (phasePartialSum C θ) atTop atTop)
    (α : d → ℝ) (H : AddSubgroup (UnitAddTorus d))
    (hH : (H : Set (UnitAddTorus d)) = tailLimit C (fun n ↦ n • (fun i ↦ (α i : UnitAddCircle)))) :
    ∃ m : ℕ, 0 < m ∧ m • (fun i ↦ (α i : UnitAddCircle)) ∈ H := by
  classical
  set a : UnitAddTorus d := fun i ↦ (α i : UnitAddCircle) with ha
  have hHclosed : IsClosed (H : Set (UnitAddTorus d)) := by rw [hH]; exact tailLimit_isClosed _ _
  -- the annihilator of `H`
  let Γ : Submodule ℤ (d → ℤ) :=
    { carrier := {k | ∀ h ∈ H, torusChar k h = 0}
      add_mem' := fun hk hk' h hh ↦ by
        simp only [Set.mem_setOf_eq] at *
        rw [torusChar_add_left, hk h hh, hk' h hh, add_zero]
      zero_mem' := fun h _ ↦ torusChar_zero_left h
      smul_mem' := fun c k hk h hh ↦ by
        simp only [Set.mem_setOf_eq] at *
        rw [torusChar_zsmul_left, hk h hh, smul_zero] }
  have hΓ : ∀ k ∈ Γ, ∃ m : ℕ, 0 < m ∧ m • torusChar k a = 0 := by
    intro k hk
    have hrat := not_irrational_of_kills C hirr α k (fun x hx ↦ hk x (by rw [← SetLike.mem_coe, hH]; exact hx))
    obtain ⟨m, hm, hmz⟩ := exists_nsmul_coe_eq_zero_of_not_irrational hrat
    exact ⟨m, hm, by rw [ha, torusChar_phase]; exact hmz⟩
  choose! m hm0 hmz using hΓ
  obtain ⟨S, hS⟩ := (Submodule.FG.of_finite : Γ.FG)
  set M := ∏ g ∈ S, m g with hM
  have hSΓ : ∀ g ∈ S, g ∈ Γ := fun g hg ↦ hS ▸ Submodule.subset_span hg
  have hMpos : 0 < M := Finset.prod_pos fun g hg ↦ hm0 g (hSΓ g hg)
  -- `M • a` is killed by the whole annihilator
  let Γ' : Submodule ℤ (d → ℤ) :=
    { carrier := {k | torusChar k (M • a) = 0}
      add_mem' := fun hk hk' ↦ by
        simp only [Set.mem_setOf_eq] at *
        rw [torusChar_add_left, hk, hk', add_zero]
      zero_mem' := torusChar_zero_left _
      smul_mem' := fun c k hk ↦ by
        simp only [Set.mem_setOf_eq] at *
        rw [torusChar_zsmul_left, hk, smul_zero] }
  have hle : Γ ≤ Γ' := by
    rw [← hS, Submodule.span_le]
    intro g hg
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m hg
    change torusChar g (M • a) = 0
    rw [map_nsmul, hM, hc, mul_nsmul, hmz g (hSΓ g hg), smul_zero]
  refine ⟨M, hMpos, ?_⟩
  by_contra hnot
  obtain ⟨k, hkH, hkx⟩ := exists_character_separating_point H hHclosed hnot
  have hkΓ : k ∈ Γ := by
    intro h hh
    have hfour := hkH h hh
    rw [mFourier_eq_torusChar_toCircle] at hfour
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa using hfour
  have h0 : torusChar k (M • a) = 0 := hle hkΓ
  apply hkx
  rw [mFourier_eq_torusChar_toCircle, h0]
  simp

/-- The correction group for Korsky's set: closed, contains `a`, and corrections from distinct subset
sums of `C` are dense in it. Replaces `exists_closed_torus_correction_group`. -/
theorem exists_closed_correction_group (C : Set ℕ)
    (hirr : ∀ θ : ℝ, Irrational θ → Tendsto (phasePartialSum C θ) atTop atTop)
    (hres : ∀ m : ℕ, 0 < m → ∀ r : ℕ, ∃ T : Finset ℕ, (∀ b ∈ T, b ∈ C) ∧ (∑ b ∈ T, b) % m = r % m)
    (α : d → ℝ) :
    ∃ H : AddSubgroup (UnitAddTorus d),
      IsClosed (H : Set (UnitAddTorus d)) ∧
      (fun i ↦ (α i : UnitAddCircle)) ∈ H ∧
      ∀ x ∈ H, ∀ O : Set (UnitAddTorus d), IsOpen O → x ∈ O →
        ∃ q : ℕ, Representable C q ∧ q • (fun i ↦ (α i : UnitAddCircle)) ∈ O := by
  classical
  set a : UnitAddTorus d := fun i ↦ (α i : UnitAddCircle) with ha
  set seq : ℕ → UnitAddTorus d := fun n ↦ n • a with hseq
  set S := tailLimit C seq with hSdef
  have hSclosed : IsClosed S := tailLimit_isClosed C seq
  obtain ⟨G, hG⟩ := compact_add_subsemigroup_is_addSubgroup S ⟨0, zero_mem_tailLimit C seq⟩
    hSclosed (fun u hu v hv ↦ tailLimit_add_mem C seq hu hv)
  obtain ⟨m, hm, hmG⟩ := exists_multiple_mem C hirr α G hG
  let H := G ⊔ AddSubgroup.zmultiples a
  -- membership: a coset representative `r < m`
  have hmemH : ∀ x, x ∈ H ↔ ∃ r < m, x - r • a ∈ G := by
    intro x
    constructor
    · intro hx
      obtain ⟨g, hg, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
      refine ⟨(n % (m : ℤ)).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hm)
        omega
      · have hnn : 0 ≤ n % (m : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hm.ne')
        have hr : (((n % (m : ℤ)).toNat : ℕ) : ℤ) = n % (m : ℤ) := Int.toNat_of_nonneg hnn
        have e1 : ((n % (m : ℤ)).toNat : ℕ) • a = (n % (m : ℤ)) • a := by
          rw [← natCast_zsmul, hr]
        have e2 : (n - n % (m : ℤ)) = (n / (m : ℤ)) * (m : ℤ) := by
          have := Int.emod_add_mul_ediv n (m : ℤ)
          linarith
        have : g + n • a - (n % (m : ℤ)).toNat • a = g + (n / (m : ℤ)) • (m • a) := by
          calc g + n • a - (n % (m : ℤ)).toNat • a = g + (n • a - (n % (m : ℤ)) • a) := by
                rw [e1, add_sub_assoc]
            _ = g + (n - n % (m : ℤ)) • a := by rw [sub_zsmul, sub_eq_add_neg]
            _ = g + ((n / (m : ℤ)) * (m : ℤ)) • a := by rw [e2]
            _ = g + (n / (m : ℤ)) • (m • a) := by rw [mul_zsmul, natCast_zsmul]
        rw [this]
        exact G.add_mem hg (G.zsmul_mem hmG _)
    · rintro ⟨r, -, hr⟩
      have : x = (x - r • a) + r • a := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup hr (AddSubgroup.nsmul_mem_zmultiples a r)
  have hHset : (H : Set (UnitAddTorus d)) =
      ⋃ r ∈ Finset.range m, (fun x ↦ x - r • a) ⁻¹' (G : Set (UnitAddTorus d)) := by
    ext x
    simp only [SetLike.mem_coe, hmemH, Set.mem_iUnion, Set.mem_preimage, Finset.mem_range,
      exists_prop]
  have hGclosed : IsClosed (G : Set (UnitAddTorus d)) := by rw [hG]; exact hSclosed
  refine ⟨H, ?_, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a), ?_⟩
  · rw [hHset]
    exact isClosed_biUnion_finset fun r _ ↦ hGclosed.preimage (continuous_id.sub continuous_const)
  · intro x hx O hO hxO
    obtain ⟨r, hrm, hrG⟩ := (hmemH x).mp hx
    obtain ⟨T, hTC, hTr⟩ := hres m hm r
    set t := ∑ b ∈ T, b with ht
    have htr : t % m = r := by rw [hTr]; exact Nat.mod_eq_of_lt hrm
    -- `x - t • a` lies in `G`
    have hyG : x - t • a ∈ G := by
      have hdecomp : t = r + m * (t / m) := by rw [← htr]; exact (Nat.mod_add_div t m).symm
      have : x - t • a = (x - r • a) - (t / m) • (m • a) := by
        conv_lhs => rw [hdecomp, add_nsmul, mul_nsmul]
        abel
      rw [this]
      exact G.sub_mem hrG (G.nsmul_mem hmG _)
    have hyS : x - t • a ∈ S := by rw [← hG]; exact hyG
    set N := T.sup id + 1 with hN
    have hyN : x - t • a ∈ closure (tailSubsetSums C seq N) := by
      rw [hSdef, tailLimit, Set.mem_iInter] at hyS
      exact hyS N
    have hO' : IsOpen ((fun z ↦ z + t • a) ⁻¹' O) := hO.preimage (continuous_id.add continuous_const)
    have hyO' : x - t • a ∈ (fun z ↦ z + t • a) ⁻¹' O := by simpa using hxO
    obtain ⟨g, hgO, s, hs, rfl⟩ := mem_closure_iff.mp hyN _ hO' hyO'
    have hdisj : Disjoint s T := by
      rw [Finset.disjoint_left]
      intro n hns hnT
      have h1 := (hs n hns).2
      have h2 : n ≤ T.sup id := Finset.le_sup (f := id) hnT
      omega
    refine ⟨∑ n ∈ s, n + t, ⟨s ∪ T, ?_, ?_⟩, ?_⟩
    · intro b hb
      rcases Finset.mem_union.mp hb with hb | hb
      · exact (hs b hb).1
      · exact hTC b hb
    · rw [Finset.sum_union hdisj]
    · simp only [Set.mem_preimage] at hgO
      rw [add_nsmul, ← LocalCassels.TorusCorrectionGroup.sum_nsmul_coeff]
      exact hgO

end

end E876
