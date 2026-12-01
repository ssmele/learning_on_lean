import E876.Translates
import E876.Residues

/-!
# Korsky, Proposition 3.3 (quadratic growth case)

Let `c` be strictly increasing, sum-free, with `c m ≤ K (m + 1)²`. Call `d` *good* if at most `d` terms
are not divisible by `d`. Good `d` are bounded (Lemma 3.1 applied to the terms divisible by `d`, divided
by `d`). For the largest good `D`, the subset sums of the terms divisible by `D`, divided by `D`, hit
every residue modulo every `q` (otherwise Lemma 3.2 makes `D d` good).
-/

open Finset

namespace E876

/-- `d` is good for `c`: all but at most `d` terms are divisible by `d`. -/
def Good (c : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ E : Finset ℕ, #E ≤ d ∧ ∀ i, ¬ d ∣ c i → i ∈ E

lemma good_one (c : ℕ → ℕ) : Good c 1 := ⟨∅, by simp, fun i h ↦ absurd (one_dvd _) h⟩

/-- If at most `e` indices fail `p`, the `j`-th index satisfying `p` is at most `j + e`. -/
lemma nth_le_add_of_few {p : ℕ → Prop} [DecidablePred p] {E : Finset ℕ} (hE : ∀ i, ¬ p i → i ∈ E)
    (j : ℕ) : Nat.nth p j ≤ j + #E := by
  have hcount : j < Nat.count p (j + #E + 1) := by
    have h1 : (range (j + #E + 1)).filter (fun i ↦ ¬ p i) ⊆ E := fun i hi ↦
      hE i (mem_filter.mp hi).2
    have h2 := card_le_card h1
    have h3 := card_filter_add_card_filter_not (s := range (j + #E + 1)) (fun x ↦ p x)
    rw [Nat.count_eq_card_filter_range]
    simp only [card_range] at h3
    omega
  have := Nat.nth_lt_of_lt_count hcount
  omega

/-- Terms divisible by `d`, divided by `d`, along the `p`-indices, form a sum-free increasing
sequence. -/
lemma sub_sumFree {c : ℕ → ℕ} (hc : StrictMono c) (hf : SeqSumFree c) {d : ℕ} (hd : 0 < d)
    {p : ℕ → Prop} [DecidablePred p] (hp : (Set.ofPred p).Infinite) (hdvd : ∀ i, p i → d ∣ c i) :
    StrictMono (fun j ↦ c (Nat.nth p j) / d) ∧ SeqSumFree (fun j ↦ c (Nat.nth p j) / d) := by
  have hmono : StrictMono (Nat.nth p) := Nat.nth_strictMono hp
  have hmul : ∀ j, c (Nat.nth p j) / d * d = c (Nat.nth p j) := fun j ↦
    Nat.div_mul_cancel (hdvd _ (Nat.nth_mem_of_infinite hp j))
  constructor
  · intro i j hij
    have := hc (hmono hij)
    rw [← hmul i, ← hmul j] at this
    exact Nat.lt_of_mul_lt_mul_right this
  · intro k S hS heq
    apply hf (Nat.nth p k) (S.image (Nat.nth p))
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      exact hmono (hS j hj)
    · simp only at heq
      rw [sum_image (fun _ _ _ _ h ↦ hmono.injective h)]
      rw [← hmul k, ← heq, sum_mul]
      exact sum_congr rfl fun j _ ↦ (hmul j).symm

/-- The arithmetic contradiction behind `good_bounded`. -/
lemma arith_contra {d s K' : ℕ} (hd : 0 < d) (hs : 0 < s) (h1 : 16 * K' * s ≤ d) (h2 : 21 * K' ≤ s)
    (h : (d + 1) * (d * s) * d ≤ K' * d ^ 2 * (9 * s ^ 2) + K' * d * (9 * d ^ 2)) : False := by
  have a1 : 189 * (16 * K' * s) * (d ^ 2 * s) ≤ 189 * d * (d ^ 2 * s) := by gcongr
  have a2 : 144 * (21 * K') * d ^ 3 ≤ 144 * s * d ^ 3 := by gcongr
  have a3 : 336 * ((d + 1) * (d * s) * d) ≤ 333 * (d ^ 3 * s) := by nlinarith
  have a4 : 0 < d ^ 3 * s := by positivity
  nlinarith

/-- Good `d` are bounded. -/
theorem good_bounded {c : ℕ → ℕ} (hc : StrictMono c) (hf : SeqSumFree c) {K : ℕ}
    (hK : ∀ m, c m ≤ K * (m + 1) ^ 2) : ∃ M, ∀ d, Good c d → d ≤ M := by
  classical
  refine ⟨400 * (K + 1) ^ 2, fun d ⟨E, hEd, hE⟩ ↦ ?_⟩
  by_contra hlt
  push_neg at hlt
  set K' := K + 1 with hK'
  have hK1 : 1 ≤ K' := by omega
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hlt
  -- the indices whose terms are divisible by `d`
  let p : ℕ → Prop := fun i ↦ d ∣ c i
  have hpinf : (Set.ofPred p).Infinite := by
    intro hfin
    obtain ⟨n, hn⟩ := hfin.bddAbove
    -- all indices above `n` and outside `E` fail, but almost all indices satisfy `p`
    have : ∀ i, n < i → i ∈ E := fun i hi ↦ hE i fun h ↦ absurd (hn h) (by omega)
    have hsub : Ioc n (n + #E + 1) ⊆ E := fun i hi ↦ this i (mem_Ioc.mp hi).1
    have := card_le_card hsub
    simp at this
    omega
  obtain ⟨hbm, hbf⟩ := sub_sumFree hc hf hd hpinf fun i h ↦ h
  set b := fun j ↦ c (Nat.nth p j) / d with hb
  have hnth : ∀ j, Nat.nth p j ≤ j + d := fun j ↦
    (nth_le_add_of_few (p := p) (fun i hi ↦ hE i hi) j).trans (by omega)
  have hbdiv : ∀ j, b j * d ≤ c (j + d) := fun j ↦ by
    simp only [hb]
    rw [Nat.div_mul_cancel (Nat.nth_mem_of_infinite hpinf j)]
    exact hc.monotone (hnth j)
  -- parameters: s = d / (16 K'), n = d + d s
  set s := d / (16 * K') with hs
  have hs1 : 21 * K' ≤ s := by
    rw [hs, Nat.le_div_iff_mul_le (by positivity)]
    nlinarith
  have hsd : 16 * K' * s ≤ d := by rw [hs]; exact Nat.mul_div_le d (16 * K')
  set n := d + d * s with hn
  have htr := translates hbm hbf (r := d) (n := n)
  -- upper bound for the right side
  have hbn : b (n - 1) * d ≤ K * (n - 1 + d + 1) ^ 2 := (hbdiv _).trans (hK _)
  have hbsum : (∑ i ∈ range d, b i) * d ≤ d * (K * (2 * d + 1) ^ 2) := by
    rw [sum_mul]
    calc ∑ i ∈ range d, b i * d ≤ ∑ _i ∈ range d, K * (2 * d + 1) ^ 2 := by
          apply sum_le_sum
          intro i hi
          have hi' := mem_range.mp hi
          refine (hbdiv i).trans ((hK _).trans ?_)
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      _ = d * (K * (2 * d + 1) ^ 2) := by simp
  have hn0 : 1 ≤ n := by rw [hn]; omega
  have hn1 : n - 1 + d + 1 = d * (s + 2) := by
    rw [show n - 1 + d + 1 = n + d by omega, hn]; ring
  rw [hn1] at hbn
  have hlhs : (d + 1) * (n - d) = (d + 1) * (d * s) := by rw [hn, Nat.add_sub_cancel_left]
  rw [hlhs] at htr
  -- multiply the translates inequality by `d` and compare
  have key : (d + 1) * (d * s) * d ≤ K * (d * (s + 2)) ^ 2 + d * (K * (2 * d + 1) ^ 2) := by
    calc (d + 1) * (d * s) * d ≤ (b (n - 1) + ∑ i ∈ range d, b i) * d := Nat.mul_le_mul_right _ htr
      _ = b (n - 1) * d + (∑ i ∈ range d, b i) * d := add_mul _ _ _
      _ ≤ _ := add_le_add hbn hbsum
  -- contradiction: the left side is about d³ s, the right about K d² s² + 9 K d³
  have hKK : K ≤ K' := by omega
  have e1 : K * (d * (s + 2)) ^ 2 ≤ K' * d ^ 2 * (9 * s ^ 2) := by
    have : (s + 2) ^ 2 ≤ 9 * s ^ 2 := by nlinarith
    calc K * (d * (s + 2)) ^ 2 = K * d ^ 2 * (s + 2) ^ 2 := by ring
      _ ≤ K' * d ^ 2 * (9 * s ^ 2) := by gcongr
  have e2 : d * (K * (2 * d + 1) ^ 2) ≤ K' * d * (9 * d ^ 2) := by
    have : (2 * d + 1) ^ 2 ≤ 9 * d ^ 2 := by nlinarith
    calc d * (K * (2 * d + 1) ^ 2) = K * d * (2 * d + 1) ^ 2 := by ring
      _ ≤ K' * d * (9 * d ^ 2) := by gcongr
  exact arith_contra hd (by omega) hsd hs1 (key.trans (add_le_add e1 e2))

/-- Korsky, Proposition 3.3: for the largest good `D`, the terms divisible by `D`, divided by `D`, have
subset sums hitting every residue modulo every positive `q`. -/
theorem prop_3_3 {c : ℕ → ℕ} (hc : StrictMono c) (hf : SeqSumFree c) {K : ℕ}
    (hK : ∀ m, c m ≤ K * (m + 1) ^ 2) :
    ∃ D, 0 < D ∧ Good c D ∧ ∀ q, 0 < q → ∀ t : ZMod q, ∃ T : Finset ℕ,
      ((∑ j ∈ T, c (Nat.nth (fun i ↦ D ∣ c i) j) / D : ℕ) : ZMod q) = t := by
  classical
  obtain ⟨M, hM⟩ := good_bounded hc hf hK
  set D := Nat.findGreatest (Good c) M with hD
  have hgood : Good c D := Nat.findGreatest_spec (P := Good c) (hM 1 (good_one c)) (good_one c)
  have hD1 : 1 ≤ D := Nat.le_findGreatest (hM 1 (good_one c)) (good_one c)
  refine ⟨D, hD1, hgood, fun q hq t ↦ ?_⟩
  by_contra hmiss
  push_neg at hmiss
  haveI : NeZero q := ⟨by omega⟩
  set p : ℕ → Prop := fun i ↦ D ∣ c i with hp
  obtain ⟨E, hED, hE⟩ := hgood
  obtain ⟨d, hd1, -, E', hE'd, hE'⟩ :=
    lemma_3_2 (x := fun j ↦ c (Nat.nth p j) / D) t (fun T h ↦ hmiss T h)
  -- `D * d` is good
  have hgood' : Good c (D * d) := by
    refine ⟨E ∪ E'.image (Nat.nth p), ?_, fun i hi ↦ ?_⟩
    · calc #(E ∪ E'.image (Nat.nth p)) ≤ #E + #E' :=
            (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
        _ ≤ D * d := by nlinarith
    · by_cases hpi : p i
      · rw [mem_union]; right
        refine mem_image.mpr ⟨Nat.count p i, hE' _ fun hdx ↦ hi ?_, Nat.nth_count hpi⟩
        rw [Nat.nth_count hpi] at hdx
        obtain ⟨y, hy⟩ := hpi
        rw [hy, Nat.mul_div_cancel_left _ (by omega)] at hdx
        rw [hy]
        exact Nat.mul_dvd_mul_left D hdx
      · exact mem_union_left _ (hE i hpi)
  have hle : D * d ≤ D := Nat.le_findGreatest (hM _ hgood') hgood'
  nlinarith

end E876
