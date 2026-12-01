import E876.Completeness
import E876.Phases
import E876.Partition

/-!
# Glue: sequence facts in the form `bergelson_simmons` takes

For a strictly increasing positive sequence `x` with eventually linear gaps: its range has divergent phase
sums at irrational phases and satisfies the Burr–Erdős growth condition; residue coverage transfers from
index sums to value sums.
-/

open Filter Finset
open LocalCassels LocalCassels.PiecewiseAssembly LocalCassels.InfiniteCoinCover

namespace E876

lemma nearestIntegerDistance_eq_nd (θ : ℝ) (n : ℕ) :
    nearestIntegerDistance (θ * n) = nd (n * θ) := by
  unfold nearestIntegerDistance nd
  rw [← abs_sub_round_eq_min, mul_comm]

lemma nearestIntegerDistance_nonneg (y : ℝ) : 0 ≤ nearestIntegerDistance y := by
  unfold nearestIntegerDistance
  exact le_min (Int.fract_nonneg y) (by linarith [Int.fract_lt_one y])

lemma phasePartialSum_mono (A : Set ℕ) (θ : ℝ) : Monotone (phasePartialSum A θ) := by
  intro M N hMN
  classical
  unfold phasePartialSum
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc le_rfl hMN))
    (fun _ _ _ ↦ nearestIntegerDistance_nonneg _)

/-- Phase divergence for the range of a sequence with eventually linear gaps. -/
theorem range_phase_tendsto (x : ℕ → ℕ) (hx : StrictMono x) (hpos : 1 ≤ x 0) (K n₀ : ℕ)
    (hK : 1 ≤ K) (hgap : ∀ n, n₀ ≤ n → x (n + 1) ≤ x n + K * (n + 1)) {θ : ℝ} (hθ : Irrational θ) :
    Tendsto (phasePartialSum (Set.range x) θ) atTop atTop := by
  classical
  apply tendsto_atTop_atTop_of_monotone (phasePartialSum_mono _ θ)
  intro B
  obtain ⟨M, hM⟩ := phase_sum_unbounded x hx K n₀ hK hgap hθ B
  refine ⟨x M, le_trans hM.le ?_⟩
  have hge : ∀ n, 1 ≤ x n := fun n ↦ hpos.trans (hx.monotone (Nat.zero_le n))
  calc ∑ n ∈ range M, nd (x n * θ) = ∑ m ∈ (range M).image x, nd (m * θ) := by
        rw [sum_image (fun _ _ _ _ h ↦ hx.injective h)]
    _ ≤ ∑ m ∈ (Icc 1 (x M)).filter (fun m ↦ m ∈ Set.range x), nd (m * θ) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
          simp only [mem_filter, mem_Icc, Set.mem_range]
          exact ⟨⟨hge n, (hx (mem_range.mp hn)).le⟩, n, rfl⟩
        · intro _ _ _; exact nd_nonneg _
    _ = phasePartialSum (Set.range x) θ (x M) := by
        unfold phasePartialSum
        exact sum_congr rfl fun m _ ↦ (nearestIntegerDistance_eq_nd θ m).symm

/-- The Burr–Erdős growth condition for the range of a sequence with eventually linear gaps. -/
theorem range_growth (b : ℕ → ℕ) (hb : StrictMono b) (hpos : 1 ≤ b 0) (C j₀ : ℕ)
    (hgap : ∀ j, j₀ ≤ j → b (j + 1) ≤ b j + C * (j + 1)) :
    (Set.range b).Infinite ∧
      ∃ K, ∀ y ∈ Set.range b, 1 ≤ y → y ≤ (∑ z ∈ smallerCoins (Set.range b) y, z) + K := by
  classical
  refine ⟨Set.infinite_range_of_injective hb.injective, ?_⟩
  obtain ⟨K, hK⟩ := burr_erdos_growth b hb hpos C j₀ hgap
  refine ⟨K, ?_⟩
  rintro _ ⟨j, rfl⟩ -
  have hge : ∀ n, 1 ≤ b n := fun n ↦ hpos.trans (hb.monotone (Nat.zero_le n))
  have hsub : (range j).image b ⊆ smallerCoins (Set.range b) (b j) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    unfold smallerCoins
    simp only [mem_filter, mem_Ico, Set.mem_range]
    exact ⟨⟨hge i, hb (mem_range.mp hi)⟩, i, rfl⟩
  have := sum_le_sum_of_subset_of_nonneg (f := fun z ↦ z) hsub (fun _ _ _ ↦ Nat.zero_le _)
  rw [sum_image (fun _ _ _ _ h ↦ hb.injective h)] at this
  linarith [hK j]

/-- Residue coverage transfers from sums over indices to sums over values. -/
theorem range_residues (x : ℕ → ℕ) (hx : StrictMono x)
    (h : ∀ q, 0 < q → ∀ t : ZMod q, ∃ T : Finset ℕ, ((∑ j ∈ T, x j : ℕ) : ZMod q) = t) :
    ∀ m : ℕ, 0 < m → ∀ r : ℕ, ∃ T : Finset ℕ, (∀ b ∈ T, b ∈ Set.range x) ∧
      (∑ b ∈ T, b) % m = r % m := by
  intro m hm r
  obtain ⟨T, hT⟩ := h m hm (r : ZMod m)
  refine ⟨T.image x, fun b hb ↦ ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_image.mp hb; exact ⟨j, rfl⟩
  · rw [sum_image (fun _ _ _ _ h ↦ hx.injective h)]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hT

end E876
