import E876.Bridge

/-!
# Bergelson–Simmons Main Theorem 2.1 (the form Korsky uses)

Pairwise disjoint `B₀, B₁, B₂, C` with the Burr–Erdős growth condition on each `Bᵢ`, phase divergence of
`C` at every irrational phase, and subset sums of `C` covering every residue class: their union is
complete. Assembled from the Erdős 254 machinery (BFW, compact correction cover) and
`exists_closed_correction_group`.
-/

open Filter Finset
open LocalCassels LocalCassels.PiecewiseAssembly LocalCassels.InfiniteCoinCover
open LocalCassels.ConditionalBohrCriterion LocalCassels.ConditionalFinalAssembly
open LocalCassels.GeneralBFWReduction LocalCassels.BFWFromSpectral

namespace E876

/-- Growth condition `b ≤ (sum of smaller elements) + K` gives syndetic subset sums. -/
lemma syndetic_of_growth {B : Set ℕ} (hB : B.Infinite)
    (hg : ∃ K, ∀ b ∈ B, 1 ≤ b → b ≤ (∑ x ∈ smallerCoins B b, x) + K) :
    ∃ K : ℕ, ∀ n : ℕ, ∃ t : Finset ℕ, (∀ b ∈ t, b ∈ B) ∧ (∑ b ∈ t, b) ≤ n ∧ n ≤ (∑ b ∈ t, b) + K := by
  obtain ⟨K, hK⟩ := hg
  exact ⟨K, infinite_prefix_growth_gives_syndetic_subsetSums B K hB hK⟩

theorem bergelson_simmons (B₀ B₁ B₂ C : Set ℕ)
    (h01 : Disjoint B₀ B₁) (h02 : Disjoint B₀ B₂) (h12 : Disjoint B₁ B₂)
    (h0C : Disjoint B₀ C) (h1C : Disjoint B₁ C) (h2C : Disjoint B₂ C)
    (hinf₀ : B₀.Infinite) (hinf₁ : B₁.Infinite) (hinf₂ : B₂.Infinite)
    (hg₀ : ∃ K, ∀ b ∈ B₀, 1 ≤ b → b ≤ (∑ x ∈ smallerCoins B₀ b, x) + K)
    (hg₁ : ∃ K, ∀ b ∈ B₁, 1 ≤ b → b ≤ (∑ x ∈ smallerCoins B₁ b, x) + K)
    (hg₂ : ∃ K, ∀ b ∈ B₂, 1 ≤ b → b ≤ (∑ x ∈ smallerCoins B₂ b, x) + K)
    (hirr : ∀ θ : ℝ, Irrational θ → Tendsto (phasePartialSum C θ) atTop atTop)
    (hres : ∀ m : ℕ, 0 < m → ∀ r : ℕ, ∃ T : Finset ℕ, (∀ b ∈ T, b ∈ C) ∧ (∑ b ∈ T, b) % m = r % m) :
    ∃ N, ∀ n, N ≤ n → Representable (B₀ ∪ B₁ ∪ C ∪ B₂) n := by
  have htwo : ∀ i : Fin 2, ∃ K : ℕ, ∀ n : ℕ, ∃ t : Finset ℕ,
      (∀ b ∈ t, b ∈ (if i = 0 then B₀ else B₁)) ∧
      (∑ b ∈ t, b) ≤ n ∧ n ≤ (∑ b ∈ t, b) + K := by
    intro i
    fin_cases i
    · simpa using syndetic_of_growth hinf₀ hg₀
    · simpa using syndetic_of_growth hinf₁ hg₁
  obtain ⟨d, α, U, hUopen, n₀, hn₀U, J, hJ, hpiece⟩ :=
    (general_bfw_implies_finite_sum_property general_bfw_from_spectral) B₀ B₁ h01 htwo
  obtain ⟨H, hHclosed, haH, hcorr⟩ := exists_closed_correction_group C hirr hres α
  obtain ⟨KD, hDsynd⟩ := syndetic_of_growth hinf₂ hg₂
  have hB01C : Disjoint (B₀ ∪ B₁) C := Set.disjoint_union_left.mpr ⟨h0C, h1C⟩
  have hB01D : Disjoint (B₀ ∪ B₁) B₂ := Set.disjoint_union_left.mpr ⟨h02, h12⟩
  exact conditional_piecewise_bohr_completeness (B₀ ∪ B₁) C B₂ hB01C hB01D h2C.symm
    (fun i ↦ (α i : UnitAddCircle)) H hHclosed haH hcorr U hUopen n₀ hn₀U J hJ hpiece KD
    (fun n ↦ by
      obtain ⟨t, htD, htlo, hthi⟩ := hDsynd n
      exact ⟨∑ b ∈ t, b, ⟨t, htD, rfl⟩, htlo, hthi⟩)

end E876
