import Erdos456Work.DeletionTotals

/-! Opens that were in scope at the end of `Erdos456Work.Sieve` (from the ported sieve sections). -/
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta


-- ===== C5.P3k: population and parameter facts

namespace Erdos456Final

open Finset Erdos456 Erdos456Goldfeld Erdos456Avg Erdos456Mertens Filter

/-- **Population.** -/
lemma pop_bound (X0 : ℕ) (hG : ∀ X : ℕ, X0 ≤ X → ∀ b : ℕ, 1 ≤ b → (b : ℝ) ≤ Real.log X →
      (X : ℝ) / (4 * Real.log (b * X : ℕ)) ≤ (Gset b X).card)
    (X B : ℕ) (ε : ℝ) (hX : X0 ≤ X) (hX2 : 2 ≤ X) (hBlog : (B : ℝ) ≤ Real.log X) (hBX : B ≤ X)
    (hBe : ε * Real.log X / 2 ≤ B) :
    ε * X / 16 ≤ ∑ b ∈ Icc 1 B, ((Gset b X).card : ℝ) := by
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpt : ∀ b ∈ Icc 1 B, (X : ℝ) / (8 * Real.log X) ≤ (Gset b X).card := by
    intro b hb
    obtain ⟨hb1, hbB⟩ := mem_Icc.mp hb
    have hbL : (b : ℝ) ≤ Real.log X := (by exact_mod_cast hbB : (b : ℝ) ≤ B).trans hBlog
    have h := hG X hX b hb1 hbL
    have hlog : Real.log ((b * X : ℕ) : ℝ) ≤ 2 * Real.log X := by
      have : ((b * X : ℕ) : ℝ) ≤ (X : ℝ) ^ 2 := by
        push_cast
        have : (b : ℝ) ≤ X := by exact_mod_cast hbB.trans hBX
        nlinarith
      have h2 := Real.log_le_log (by exact_mod_cast (by positivity : 0 < b * X)) this
      rw [Real.log_pow] at h2; exact_mod_cast h2
    have hlpos : 0 < Real.log ((b * X : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by nlinarith : 1 < b * X))
    calc (X : ℝ) / (8 * Real.log X) ≤ (X : ℝ) / (4 * Real.log ((b * X : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ _ := h
  refine le_trans ?_ (sum_le_sum hpt)
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right]
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  have : ε * Real.log X / 2 * X ≤ (B : ℝ) * X := mul_le_mul_of_nonneg_right hBe (by positivity)
  nlinarith

/-- `W = ⌊X^{1/40}⌋`: `2 ≤ W`, `W ≤ X^{1/40}`, `log X/80 ≤ log W`. -/
lemma W_facts (X : ℕ) (h2 : 2 ≤ (X : ℝ) ^ (1 / 40 : ℝ)) (hl : 80 * Real.log 2 ≤ Real.log X) :
    2 ≤ ⌊(X : ℝ) ^ (1 / 40 : ℝ)⌋₊ ∧ (⌊(X : ℝ) ^ (1 / 40 : ℝ)⌋₊ : ℝ) ≤ (X : ℝ) ^ (1 / 40 : ℝ) ∧
      Real.log X / 80 ≤ Real.log ⌊(X : ℝ) ^ (1 / 40 : ℝ)⌋₊ := by
  set r := (X : ℝ) ^ (1 / 40 : ℝ)
  have hr0 : 0 < r := by linarith
  have hW1 : r - 1 < ⌊r⌋₊ := Nat.sub_one_lt_floor r
  have hW2 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0.le
  refine ⟨?_, hW2, ?_⟩
  · have : (1 : ℝ) < ⌊r⌋₊ := by linarith
    have : 1 < ⌊r⌋₊ := by exact_mod_cast this
    omega
  · have hX0 : (0 : ℝ) < X := by
      rcases Nat.eq_zero_or_pos X with h | h
      · rw [h] at hl; simp at hl; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      · exact_mod_cast h
    have h := Real.log_le_log (by positivity) (show r / 2 ≤ ⌊r⌋₊ by linarith)
    rw [Real.log_div hr0.ne' (by norm_num), Real.log_rpow hX0] at h
    linarith

end Erdos456Final

#print axioms Erdos456Final.pop_bound
#print axioms Erdos456Final.W_facts
