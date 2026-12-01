import FormalConjectures.ErdosProblems.«876»
import E876.Translates

/-!
# From the formal-conjectures statement to sequences

An infinite sum-free `A` with `gap A n < n` eventually is enumerated by `a = Nat.nth (· ∈ A)`, a strictly
increasing sum-free sequence with `a (m + 1) ≤ a m + m` eventually, hence `a m ≤ K (m + 1)²`.
-/

open Finset Filter

namespace E876

lemma seqSumFree_comp {a : ℕ → ℕ} (ha : SeqSumFree a) {f : ℕ → ℕ} (hf : StrictMono f) :
    SeqSumFree (a ∘ f) := by
  intro k S hS heq
  apply ha (f k) (S.image f) (fun i hi ↦ ?_)
  · rw [sum_image (fun _ _ _ _ h ↦ hf.injective h)]; exact heq
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact hf (hS j hj)

theorem setup {A : Set ℕ} (hinf : A.Infinite) (hsf : Erdos876.IsSubsetSumFree A)
    (hgap : ∀ᶠ n in atTop, Erdos876.gap A n < n) :
    StrictMono (Nat.nth (· ∈ A)) ∧ SeqSumFree (Nat.nth (· ∈ A)) ∧ (∀ k, Nat.nth (· ∈ A) k ∈ A) ∧
      ∃ N, ∀ m, N ≤ m → Nat.nth (· ∈ A) (m + 1) ≤ Nat.nth (· ∈ A) m + m := by
  classical
  set a := Nat.nth (· ∈ A) with ha
  have hmono : StrictMono a := Nat.nth_strictMono hinf
  have hmem : ∀ k, a k ∈ A := fun k ↦ Nat.nth_mem_of_infinite hinf k
  refine ⟨hmono, ?_, hmem, ?_⟩
  · intro k S hS heq
    refine (hsf (a k) (hmem k)).2 ⟨S.image a, ?_, ?_⟩
    · intro b hb
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
      exact ⟨hmem i, hmono (hS i hi)⟩
    · rw [sum_image (fun _ _ _ _ h ↦ hmono.injective h)]; exact heq.symm
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hgap
    refine ⟨N, fun m hm ↦ ?_⟩
    have h := hN (m + 1) (by omega)
    simp only [Erdos876.gap, Nat.add_sub_cancel] at h
    have := hmono (Nat.lt_succ_self m)
    rw [← ha] at h
    omega

/-- Linear gaps give a quadratic bound. -/
lemma quadratic_of_gaps {a : ℕ → ℕ} (ha : Monotone a) {N : ℕ}
    (hN : ∀ m, N ≤ m → a (m + 1) ≤ a m + m) : ∀ m, a m ≤ (a N + 1) * (m + 1) ^ 2 := by
  have h1 : ∀ m, N ≤ m → a m ≤ a N + m * m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => omega
    | succ m hm ih => have := hN m hm; nlinarith
  intro m
  rcases le_total N m with hm | hm
  · have := h1 m hm; nlinarith
  · calc a m ≤ a N := ha hm
      _ ≤ (a N + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))

end E876
