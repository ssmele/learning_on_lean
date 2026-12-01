import E876.Glue
import E876.Divisibility
import E876.Setup

/-!
# Erdős 876 (i) is false (Korsky, Theorem 2.1(i) with F = 1)

Given a strictly increasing sum-free `a` with `a (m + 1) ≤ a m + m` eventually:
* `c j = a (4 j)` is sum-free with quadratic growth; Prop 3.3 gives `D` and `x j = c (σ j) / D` whose range
  `C'` has residue coverage, and Prop 3.5 gives divergent irrational phase sums;
* the terms at the other indices are grouped (`G g`); the averages `s g` split into `B₀, B₁, B₂`
  (`g ≡ 0, 1, 2 mod 3`, `g ≥ 1`), each with the Burr–Erdős growth condition; group 0 is the reserve;
* Bergelson–Simmons makes `B₀ ∪ B₁ ∪ C' ∪ B₂` complete. Writing `x j - s 0` as a subset sum and
  multiplying by `D` expresses `a (4 σ j)` as a sum of earlier terms, contradicting sum-freeness.
-/

open Filter Finset
open LocalCassels LocalCassels.PiecewiseAssembly

namespace E876

/-- Linear gaps from `N₀` on: `a q ≤ a p + (q - p) q`. -/
lemma diff_bound {a : ℕ → ℕ} {N₀ : ℕ} (hN : ∀ m, N₀ ≤ m → a (m + 1) ≤ a m + m) {p q : ℕ}
    (hp : N₀ ≤ p) (hpq : p ≤ q) : a q ≤ a p + (q - p) * q := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    have := hN q (by omega)
    have h2 : (q - p) * q + q ≤ (q + 1 - p) * (q + 1) := by
      rw [show q + 1 - p = (q - p) + 1 by omega]; nlinarith
    omega

lemma rho_add_le (p d : ℕ) : rho (p + d) ≤ rho p + 2 * d + 3 := by unfold rho; omega

/-- No collision: a sum of terms at indices not divisible by 4 is not a term at an index divisible by 4. -/
lemma no_collision {a : ℕ → ℕ} (ha : StrictMono a) (hf : SeqSumFree a) (G : Finset ℕ) (i : ℕ)
    (heq : ∑ k ∈ G, a (rho k) = a (4 * i)) : False := by
  classical
  apply hf (4 * i) (G.image rho)
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    have hle : a (rho k) ≤ a (4 * i) :=
      heq ▸ single_le_sum (f := fun k ↦ a (rho k)) (fun _ _ ↦ Nat.zero_le _) hk
    have hne : rho k ≠ 4 * i := fun h ↦ rho_not_dvd k ⟨i, h⟩
    exact ha.lt_iff_lt.mp (lt_of_le_of_ne hle fun h ↦ hne (ha.injective h))
  · rw [sum_image (fun _ _ _ _ h ↦ rho_strictMono.injective h)]; exact heq

theorem no_sumFree_linear_gaps {a : ℕ → ℕ} (ha : StrictMono a) (hf : SeqSumFree a) {N₀ : ℕ}
    (hN : ∀ m, N₀ ≤ m → a (m + 1) ≤ a m + m) : False := by
  classical
  have hapos : ∀ m, 1 ≤ a m := fun m ↦ hf.pos m
  -- the sequence `c`
  set c : ℕ → ℕ := fun j ↦ a (4 * j) with hc
  have h4 : StrictMono (fun j : ℕ ↦ 4 * j) := fun i j h ↦ by show 4 * i < 4 * j; omega
  have hcm : StrictMono c := ha.comp h4
  have hcs : SeqSumFree c := seqSumFree_comp hf h4
  have hquad := quadratic_of_gaps ha.monotone hN
  have hcq : ∀ m, c m ≤ 16 * (a N₀ + 1) * (m + 1) ^ 2 := fun m ↦ by
    have h1 := hquad (4 * m)
    have h2 : (4 * m + 1) ^ 2 ≤ 16 * (m + 1) ^ 2 :=
      calc (4 * m + 1) ^ 2 ≤ (4 * (m + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 16 * (m + 1) ^ 2 := by ring
    calc c m = a (4 * m) := rfl
      _ ≤ (a N₀ + 1) * (4 * m + 1) ^ 2 := h1
      _ ≤ (a N₀ + 1) * (16 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ h2
      _ = 16 * (a N₀ + 1) * (m + 1) ^ 2 := by ring
  obtain ⟨D, hD, ⟨E, hED, hE⟩, hres⟩ := prop_3_3 hcm hcs hcq
  -- the terms of `c` divisible by `D`
  set p : ℕ → Prop := fun j ↦ D ∣ c j with hp
  have hpinf : (Set.ofPred p).Infinite := by
    intro hfin
    obtain ⟨n, hn⟩ := hfin.bddAbove
    have hall : ∀ i, n < i → i ∈ E := fun i hi ↦ hE i fun h ↦ absurd (hn h) (by omega)
    have := card_le_card (show Ioc n (n + #E + 1) ⊆ E from fun i hi ↦ hall i (mem_Ioc.mp hi).1)
    simp at this
    omega
  set σ := Nat.nth p with hσdef
  have hσ : StrictMono σ := Nat.nth_strictMono hpinf
  have hσle : ∀ j, σ j ≤ j + #E := nth_le_add_of_few (p := p) (fun i hi ↦ hE i hi)
  obtain ⟨hxm, -⟩ := sub_sumFree hcm hcs hD hpinf fun i h ↦ h
  set x : ℕ → ℕ := fun j ↦ c (σ j) / D with hx
  have hxD : ∀ j, x j * D = a (4 * σ j) := fun j ↦
    Nat.div_mul_cancel (Nat.nth_mem_of_infinite hpinf j)
  have hxpos : 1 ≤ x 0 := by
    have h1 := hxD 0
    have h2 := hapos (4 * σ 0)
    rcases Nat.eq_zero_or_pos (x 0) with h | h
    · rw [h, zero_mul] at h1; omega
    · exact h
  -- linear gaps for `x`
  have hxgap : ∀ j, N₀ ≤ j → x (j + 1) ≤ x j + 16 * (#E + 1) ^ 2 * (j + 1) := by
    intro j hj
    have hσj : j ≤ σ j := hσ.id_le j
    have hσj1 : σ (j + 1) ≤ j + 1 + #E := hσle (j + 1)
    have hlt : σ j < σ (j + 1) := hσ (Nat.lt_succ_self j)
    have hd := diff_bound hN (p := 4 * σ j) (q := 4 * σ (j + 1)) (by omega) (by omega)
    have hb1 : (4 * σ (j + 1) - 4 * σ j) * (4 * σ (j + 1)) ≤ 16 * (#E + 1) ^ 2 * (j + 1) := by
      have e1 : 4 * σ (j + 1) - 4 * σ j ≤ 4 * (#E + 1) := by omega
      have e2 : 4 * σ (j + 1) ≤ 4 * ((#E + 1) * (j + 1)) := by nlinarith
      calc (4 * σ (j + 1) - 4 * σ j) * (4 * σ (j + 1))
          ≤ (4 * (#E + 1)) * (4 * ((#E + 1) * (j + 1))) := Nat.mul_le_mul e1 e2
        _ = 16 * (#E + 1) ^ 2 * (j + 1) := by ring
    have h1 := hxD j
    have h2 := hxD (j + 1)
    have hle : x (j + 1) * D ≤ x j * D + 16 * (#E + 1) ^ 2 * (j + 1) := by omega
    by_contra hlt
    push Not at hlt
    have h3 : (x j + 16 * (#E + 1) ^ 2 * (j + 1) + 1) * D ≤ x (j + 1) * D :=
      Nat.mul_le_mul_right _ hlt
    have h4 : 16 * (#E + 1) ^ 2 * (j + 1) + 1 ≤ (16 * (#E + 1) ^ 2 * (j + 1) + 1) * D :=
      Nat.le_mul_of_pos_right _ hD
    nlinarith
  -- `C'` facts
  have hCirr : ∀ θ : ℝ, Irrational θ → Tendsto (phasePartialSum (Set.range x) θ) atTop atTop :=
    fun θ hθ ↦ range_phase_tendsto x hxm hxpos _ N₀ (Nat.succ_le_of_lt (by positivity)) hxgap hθ
  have hCres := range_residues x hxm hres
  -- groups
  set L := grp D with hL
  have hLpos : 0 < L := grp_pos D
  choose G hGsub0 hGcard hGres using fun g ↦ exists_group a hD g
  have hGsub : ∀ g, G g ⊆ Ico (g * L) ((g + 1) * L) := hGsub0
  have hLg : ∀ g, 0 < (g + 1) * L := fun g ↦ Nat.mul_pos (by omega) hLpos
  set t : ℕ → ℕ := fun g ↦ ∑ k ∈ G g, a (rho k) with ht
  have htD : ∀ g, D ∣ t g := fun g ↦ by
    obtain ⟨r, hr⟩ := hGres g
    exact dvd_sum_of_same_residue (hGcard g) _ hr
  set s : ℕ → ℕ := fun g ↦ t g / D with hs
  have hsD : ∀ g, s g * D = t g := fun g ↦ Nat.div_mul_cancel (htD g)
  have harho : StrictMono (fun k ↦ a (rho k)) := ha.comp rho_strictMono
  have hlo : ∀ g, a (rho (g * L)) ≤ s g := by
    intro g
    have : D * a (rho (g * L)) ≤ t g := by
      calc D * a (rho (g * L)) = ∑ _k ∈ G g, a (rho (g * L)) := by rw [sum_const, hGcard]; rfl
        _ ≤ t g := sum_le_sum fun k hk ↦ harho.monotone (mem_Ico.mp (hGsub g hk)).1
    rw [← hsD] at this; nlinarith
  have hhi : ∀ g, s g ≤ a (rho ((g + 1) * L - 1)) := by
    intro g
    have : t g ≤ D * a (rho ((g + 1) * L - 1)) := by
      calc t g ≤ ∑ _k ∈ G g, a (rho ((g + 1) * L - 1)) :=
            sum_le_sum fun k hk ↦ harho.monotone (Nat.le_sub_one_of_lt (mem_Ico.mp (hGsub g hk)).2)
        _ = D * a (rho ((g + 1) * L - 1)) := by rw [sum_const, hGcard]; rfl
    rw [← hsD] at this; nlinarith
  have hsm : StrictMono s := strictMono_nat_of_lt_succ fun g ↦ by
    have h1 := hhi g
    have h2 := hlo (g + 1)
    have h3 : a (rho ((g + 1) * L - 1)) < a (rho ((g + 1) * L)) := harho (by have := hLg g; omega)
    omega
  have hspos : ∀ g, 1 ≤ s g := fun g ↦ (hapos _).trans (hlo g)
  -- linear gaps for `s` at distance 3
  set Cs := (8 * L + 1) * (8 * L + 3) with hCs
  have hsgap : ∀ g, N₀ ≤ g → s (g + 3) ≤ s g + Cs * (g + 1) := by
    intro g hg
    have h1 := hhi (g + 3)
    have h2 := hlo g
    have hp0 : N₀ ≤ rho (g * L) := by have := le_rho (g * L); nlinarith
    have hq : (g + 3 + 1) * L - 1 = g * L + (4 * L - 1) := by
      rw [show (g + 3 + 1) * L = g * L + 4 * L by ring]; omega
    have hrq := rho_add_le (g * L) (4 * L - 1)
    rw [← hq] at hrq
    have hpq : rho (g * L) ≤ rho ((g + 3 + 1) * L - 1) := rho_strictMono.monotone (by omega)
    have hd := diff_bound hN hp0 hpq
    have hr2 : rho ((g + 3 + 1) * L - 1) ≤ (g + 1) * (8 * L + 3) := by
      have h1 := rho_le ((g + 3 + 1) * L - 1)
      have h2 : (g + 3 + 1) * L ≤ 4 * ((g + 1) * L) := by nlinarith
      have h3 : (g + 1) * (8 * L + 3) = 8 * ((g + 1) * L) + 3 * (g + 1) := by ring
      omega
    have hdiff : rho ((g + 3 + 1) * L - 1) - rho (g * L) ≤ 8 * L + 1 := by omega
    have : (rho ((g + 3 + 1) * L - 1) - rho (g * L)) * rho ((g + 3 + 1) * L - 1) ≤
        Cs * (g + 1) := by
      calc _ ≤ (8 * L + 1) * ((g + 1) * (8 * L + 3)) := Nat.mul_le_mul hdiff hr2
        _ = Cs * (g + 1) := by rw [hCs]; ring
    omega
  -- the three sets
  have hbseq : ∀ i, 1 ≤ i → i ≤ 3 → StrictMono (fun j ↦ s (3 * j + i)) ∧ 1 ≤ s (3 * 0 + i) ∧
      ∀ j, N₀ ≤ j → s (3 * (j + 1) + i) ≤ s (3 * j + i) + 4 * Cs * (j + 1) := by
    intro i hi1 hi3
    refine ⟨hsm.comp fun j j' h ↦ by omega, hspos _, fun j hj ↦ ?_⟩
    have := hsgap (3 * j + i) (by omega)
    rw [show 3 * (j + 1) + i = 3 * j + i + 3 by ring]
    have : Cs * (3 * j + i + 1) ≤ 4 * Cs * (j + 1) := by nlinarith
    omega
  obtain ⟨hb3m, hb3p, hb3g⟩ := hbseq 3 (by norm_num) le_rfl
  obtain ⟨hb1m, hb1p, hb1g⟩ := hbseq 1 le_rfl (by norm_num)
  obtain ⟨hb2m, hb2p, hb2g⟩ := hbseq 2 (by norm_num) (by norm_num)
  obtain ⟨hinf₀, hg₀⟩ := range_growth _ hb3m hb3p _ N₀ hb3g
  obtain ⟨hinf₁, hg₁⟩ := range_growth _ hb1m hb1p _ N₀ hb1g
  obtain ⟨hinf₂, hg₂⟩ := range_growth _ hb2m hb2p _ N₀ hb2g
  set B₀ := Set.range fun j ↦ s (3 * j + 3)
  set B₁ := Set.range fun j ↦ s (3 * j + 1)
  set B₂ := Set.range fun j ↦ s (3 * j + 2)
  set C' := Set.range x
  -- disjointness
  have hsx : ∀ g j, s g ≠ x j := by
    intro g j h
    apply no_collision ha hf (G g) (σ j)
    rw [← hxD, ← h, hsD]
  have hdisjBB : ∀ i i', i % 3 ≠ i' % 3 → Disjoint (Set.range fun j ↦ s (3 * j + i))
      (Set.range fun j ↦ s (3 * j + i')) := by
    intro i i' hii'
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨j', hj'⟩
    have := hsm.injective hj'
    omega
  have hdisjBC : ∀ i, Disjoint (Set.range fun j ↦ s (3 * j + i)) C' := by
    intro i
    rw [Set.disjoint_left]
    rintro _ ⟨j, rfl⟩ ⟨j', hj'⟩
    exact hsx _ _ hj'.symm
  obtain ⟨NB, hNB⟩ := bergelson_simmons B₀ B₁ B₂ C' (hdisjBB 3 1 (by norm_num))
    (hdisjBB 3 2 (by norm_num)) (hdisjBB 1 2 (by norm_num)) (hdisjBC 3) (hdisjBC 1) (hdisjBC 2)
    hinf₀ hinf₁ hinf₂ hg₀ hg₁ hg₂ hCirr hCres
  -- the contradiction
  obtain ⟨j, hj⟩ : ∃ j, NB + s 0 + 1 ≤ x j := ⟨NB + s 0 + 1, hxm.id_le _⟩
  obtain ⟨F, hFsub, hFsum⟩ := hNB (x j - s 0) (by omega)
  -- every element of `F` is a value of `x` or an average `s g` with `g ≥ 1`
  have hFtype : ∀ f ∈ F, (∃ j', x j' = f) ∨ ∃ g, 1 ≤ g ∧ s g = f := by
    intro f hf
    rcases hFsub f hf with ((⟨j', rfl⟩ | ⟨j', rfl⟩) | ⟨j', rfl⟩) | ⟨j', rfl⟩
    · exact Or.inr ⟨_, by omega, rfl⟩
    · exact Or.inr ⟨_, by omega, rfl⟩
    · exact Or.inl ⟨j', rfl⟩
    · exact Or.inr ⟨_, by omega, rfl⟩
  let idx : ℕ → Finset ℕ := fun f ↦
    if h : ∃ j', x j' = f then {4 * σ (Nat.find h)}
    else if h' : ∃ g, 1 ≤ g ∧ s g = f then (G (Nat.find h')).image rho else ∅
  have hFlt : ∀ f ∈ F, f < x j := by
    intro f hf
    have : f ≤ ∑ f' ∈ F, f' := single_le_sum (f := fun f' ↦ f') (fun _ _ ↦ Nat.zero_le _) hf
    have := hspos 0
    omega
  have hidx_sum : ∀ f ∈ F, ∑ i ∈ idx f, a i = f * D := by
    intro f hf
    simp only [idx]
    split_ifs with h h'
    · rw [sum_singleton, ← hxD, Nat.find_spec h]
    · rw [sum_image (fun _ _ _ _ e ↦ rho_strictMono.injective e)]
      calc ∑ k ∈ G (Nat.find h'), a (rho k) = t (Nat.find h') := rfl
        _ = s (Nat.find h') * D := (hsD _).symm
        _ = f * D := congrArg (· * D) (Nat.find_spec h').2
    · rcases hFtype f hf with h1 | h1 <;> contradiction
  have hidx_notmem : ∀ f ∈ F, 4 * σ j ∉ idx f := by
    intro f hf hmem
    simp only [idx] at hmem
    split_ifs at hmem with h h'
    · rw [mem_singleton] at hmem
      have hjj : Nat.find h = j := hσ.injective (by omega)
      have := Nat.find_spec h
      rw [hjj] at this
      exact absurd (hFlt f hf) (by omega)
    · obtain ⟨k, -, hk⟩ := mem_image.mp hmem
      exact rho_not_dvd k ⟨σ j, hk⟩
    · simp at hmem
  have hgroup_disj : ∀ g g', g ≠ g' → Disjoint ((G g).image rho) ((G g').image rho) := by
    intro g g' hgg'
    rw [disjoint_image rho_strictMono.injective, Finset.disjoint_left]
    intro k hk hk'
    have h1 := mem_Ico.mp (hGsub g hk)
    have h2 := mem_Ico.mp (hGsub g' hk')
    rcases lt_or_gt_of_ne hgg' with h | h
    · have : (g + 1) * L ≤ g' * L := Nat.mul_le_mul_right _ h
      omega
    · have : (g' + 1) * L ≤ g * L := Nat.mul_le_mul_right _ h
      omega
  have hidx_reserve : ∀ f ∈ F, Disjoint (idx f) ((G 0).image rho) := by
    intro f hf
    simp only [idx]
    split_ifs with h h'
    · rw [disjoint_singleton_left]
      intro hmem
      obtain ⟨k, -, hk⟩ := mem_image.mp hmem
      exact rho_not_dvd k ⟨_, hk⟩
    · exact hgroup_disj _ _ (by have := (Nat.find_spec h').1; omega)
    · exact disjoint_empty_left _
  have hcases : ∀ f ∈ F, (∃ j', x j' = f ∧ idx f = {4 * σ j'}) ∨
      (∃ g, 1 ≤ g ∧ s g = f ∧ idx f = (G g).image rho) := by
    intro f hf
    by_cases h : ∃ j', x j' = f
    · exact Or.inl ⟨Nat.find h, Nat.find_spec h, by simp only [idx, dif_pos h]⟩
    · have h' : ∃ g, 1 ≤ g ∧ s g = f := (hFtype f hf).resolve_left h
      exact Or.inr ⟨Nat.find h', (Nat.find_spec h').1, (Nat.find_spec h').2,
        by simp only [idx, dif_neg h, dif_pos h']⟩
  have hidx_pair : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → Disjoint (idx f) (idx f') := by
    intro f hf f' hf' hff'
    rcases hcases f hf with ⟨j1, hj1, e1⟩ | ⟨g1, -, hs1, e1⟩ <;>
      rcases hcases f' hf' with ⟨j2, hj2, e2⟩ | ⟨g2, -, hs2, e2⟩ <;> rw [e1, e2]
    · rw [disjoint_singleton]
      intro he
      apply hff'
      rw [← hj1, ← hj2, hσ.injective (show σ j1 = σ j2 by omega)]
    · rw [disjoint_singleton_left]
      intro hmem
      obtain ⟨k, -, hk⟩ := mem_image.mp hmem
      exact rho_not_dvd k ⟨_, hk⟩
    · rw [disjoint_singleton_right]
      intro hmem
      obtain ⟨k, -, hk⟩ := mem_image.mp hmem
      exact rho_not_dvd k ⟨_, hk⟩
    · apply hgroup_disj
      intro he
      apply hff'
      rw [← hs1, ← hs2, he]
  -- assemble the index set
  set S := F.biUnion idx ∪ (G 0).image rho with hS
  have hdisjS : Disjoint (F.biUnion idx) ((G 0).image rho) := by
    rw [disjoint_biUnion_left]; exact hidx_reserve
  have hsumS : ∑ i ∈ S, a i = a (4 * σ j) := by
    rw [hS, sum_union hdisjS, sum_biUnion (fun f hf f' hf' h ↦ hidx_pair f hf f' hf' h),
      sum_image (fun _ _ _ _ e ↦ rho_strictMono.injective e)]
    rw [sum_congr rfl hidx_sum, ← sum_mul, hFsum]
    have h0 : ∑ k ∈ G 0, a (rho k) = s 0 * D := (hsD 0).symm
    rw [h0, ← hxD, ← add_mul, Nat.sub_add_cancel (by have := hspos 0; omega)]
  have hnotS : 4 * σ j ∉ S := by
    rw [hS, mem_union, not_or, mem_biUnion]
    refine ⟨fun ⟨f, hf, hmem⟩ ↦ hidx_notmem f hf hmem, fun hmem ↦ ?_⟩
    obtain ⟨k, -, hk⟩ := mem_image.mp hmem
    exact rho_not_dvd k ⟨σ j, hk⟩
  apply hf (4 * σ j) S
  · intro i hi
    have hle : a i ≤ a (4 * σ j) := hsumS ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    have hne : i ≠ 4 * σ j := fun h ↦ hnotS (h ▸ hi)
    exact ha.lt_iff_lt.mp (lt_of_le_of_ne hle fun h ↦ hne (ha.injective h))
  · exact hsumS

end E876

namespace E876

/-- Erdős Problem 876 (i) is false: no infinite sum-free set has `a_{n+1} - a_n < n` for all large `n`. -/
theorem erdos_876_parts_i_disproved : ¬ (type_of% @Erdos876.erdos_876.parts.i) := by
  rintro ⟨A, hinf, hsf, hgap⟩
  obtain ⟨hm, hs, -, N, hN⟩ := setup hinf hsf hgap
  exact no_sumFree_linear_gaps hm hs hN

end E876
