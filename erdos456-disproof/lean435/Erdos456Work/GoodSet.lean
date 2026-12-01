import Erdos456Work.Reduction

/-! Opens that were in scope at the end of `Erdos456Work.Sieve` (from the ported sieve sections). -/
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta


-- ===== C5.P3d: the good set and the counting inequality

namespace Erdos456Final

open Finset Erdos456 Erdos456Goldfeld

/-- The large prime and cofactor of `n`. -/
def Pn (n : ℕ) : ℕ := Erdos456D.Pmax n
def sn (n : ℕ) : ℕ := n / Erdos456D.Pmax n

/-- Regular cofactor: `Φ(s) ≤ M₀` and `U(s) ≤ M₁`. -/
def Reg (M0 M1 : ℝ) (s : ℕ) : Prop := Erdos456E.Phi s ≤ M0 ∧ Erdos456Avg.U s ≤ M1

/-- An earlier prime `in + 1`, `i < b`. -/
def Eset (b X : ℕ) : Finset ℕ := (Gset b X).filter (fun n ↦ ∃ i, 1 ≤ i ∧ i < b ∧ (i * n + 1).Prime)

/-- Irregular cofactor. -/
def Iset (M0 M1 : ℝ) (b X : ℕ) : Finset ℕ := (Gset b X).filter (fun n ↦ ¬ Reg M0 M1 (sn n))

/-- Regular cofactor with a witness. -/
def Wset (M0 M1 : ℝ) (b X : ℕ) : Finset ℕ :=
  (Gset b X).filter (fun n ↦ Reg M0 M1 (sn n) ∧ ∃ g u, g ∣ sn n ∧ g < sn n ∧ 1 ≤ u ∧
    (g * u * Pn n + 1).Prime ∧ g * u * m (sn n / g) < b * sn n)

def Good (M0 M1 : ℝ) (b X : ℕ) : Finset ℕ := Gset b X \ (Eset b X ∪ Iset M0 M1 b X ∪ Wset M0 M1 b X)

lemma good_spec {M0 M1 : ℝ} {b X n : ℕ} (hb : 1 ≤ b) (hn : n ∈ Good M0 M1 b X) :
    n < X ∧ m n = p n ∧ p n = b * n + 1 := by
  simp only [Good, mem_sdiff, mem_union, not_or] at hn
  obtain ⟨hG, ⟨hE, hI⟩, hW⟩ := hn
  obtain ⟨hn2, hPp, hns, hs0, hPX, hbs, hnX, _⟩ := G_structure hb hG
  have hpr : (b * n + 1).Prime := by
    simp only [Gset, Qset, mem_filter] at hG; exact hG.1.2.2
  have hfirst : ∀ i, 1 ≤ i → i < b → ¬ (i * n + 1).Prime := by
    intro i hi hib hp
    exact hE (mem_filter.mpr ⟨hG, i, hi, hib, hp⟩)
  have hreg : Reg M0 M1 (sn n) := by
    by_contra h; exact hI (mem_filter.mpr ⟨hG, h⟩)
  have hnow : ∀ g u : ℕ, g ∣ sn n → g < sn n → 1 ≤ u → (g * u * Pn n + 1).Prime →
      ¬ g * u * m (sn n / g) < b * sn n := by
    intro g u h1 h2 h3 h4 h5
    exact hW (mem_filter.mpr ⟨hG, hreg, g, u, h1, h2, h3, h4, h5⟩)
  refine ⟨hnX, m_eq_p_of_good hn2 hns hPp hs0 hbs hpr hfirst hnow, p_eq_of_first_prime hn2 hpr hfirst⟩

lemma good_disjoint {M0 M1 : ℝ} {X : ℕ} : ∀ b ∈ Icc 1 X, ∀ b' ∈ Icc 1 X, b ≠ b' →
    Disjoint (Good M0 M1 b X) (Good M0 M1 b' X) := by
  intro b hb b' hb' hne
  rw [Finset.disjoint_left]
  intro n h1 h2
  obtain ⟨_, _, hp1⟩ := good_spec (mem_Icc.mp hb).1 h1
  obtain ⟨_, _, hp2⟩ := good_spec (mem_Icc.mp hb').1 h2
  have hn2 : 2 ≤ n := by
    simp only [Good, mem_sdiff] at h1
    exact (G_structure (mem_Icc.mp hb).1 h1.1).1
  apply hne
  have : b * n = b' * n := by omega
  exact Nat.eq_of_mul_eq_mul_right (by omega) this

/-- **Counting inequality.** -/
theorem count_ge (M0 M1 : ℝ) (X B : ℕ) (hBX : B ≤ X) :
    ∑ b ∈ Icc 1 B, (((Gset b X).card : ℝ) - (Eset b X).card - (Iset M0 M1 b X).card -
        (Wset M0 M1 b X).card) ≤ (Nat.count (fun n ↦ m n = p n) X : ℝ) := by
  classical
  have h1 : ∀ b ∈ Icc 1 B, ((Gset b X).card : ℝ) - (Eset b X).card - (Iset M0 M1 b X).card -
      (Wset M0 M1 b X).card ≤ (Good M0 M1 b X).card := by
    intro b _
    have hsd := card_sdiff_add_card_inter (Gset b X) (Eset b X ∪ Iset M0 M1 b X ∪ Wset M0 M1 b X)
    have hint : ((Gset b X) ∩ (Eset b X ∪ Iset M0 M1 b X ∪ Wset M0 M1 b X)).card ≤
        (Eset b X).card + (Iset M0 M1 b X).card + (Wset M0 M1 b X).card := by
      calc _ ≤ (Eset b X ∪ Iset M0 M1 b X ∪ Wset M0 M1 b X).card := card_le_card inter_subset_right
        _ ≤ (Eset b X ∪ Iset M0 M1 b X).card + (Wset M0 M1 b X).card := card_union_le _ _
        _ ≤ _ := by have := card_union_le (Eset b X) (Iset M0 M1 b X); omega
    have : ((Good M0 M1 b X).card : ℝ) + ((Gset b X) ∩ (Eset b X ∪ Iset M0 M1 b X ∪ Wset M0 M1 b X)).card =
        (Gset b X).card := by exact_mod_cast hsd
    have hint' : (((Gset b X) ∩ (Eset b X ∪ Iset M0 M1 b X ∪ Wset M0 M1 b X)).card : ℝ) ≤
        (Eset b X).card + (Iset M0 M1 b X).card + (Wset M0 M1 b X).card := by exact_mod_cast hint
    linarith
  refine (sum_le_sum h1).trans ?_
  have hdisj : (↑(Icc 1 B) : Set ℕ).PairwiseDisjoint (fun b ↦ Good M0 M1 b X) := by
    intro b hb b' hb' hne
    exact good_disjoint b (by simp only [coe_Icc, Set.mem_Icc] at hb; exact mem_Icc.mpr ⟨hb.1, hb.2.trans hBX⟩)
      b' (by simp only [coe_Icc, Set.mem_Icc] at hb'; exact mem_Icc.mpr ⟨hb'.1, hb'.2.trans hBX⟩) hne
  have hsub : (Icc 1 B).biUnion (fun b ↦ Good M0 M1 b X) ⊆ (range X).filter (fun n ↦ m n = p n) := by
    intro n hn
    obtain ⟨b, hb, hnb⟩ := mem_biUnion.mp hn
    obtain ⟨hnX, hmp, _⟩ := good_spec (mem_Icc.mp hb).1 hnb
    exact mem_filter.mpr ⟨mem_range.mpr hnX, hmp⟩
  rw [Nat.count_eq_card_filter_range]
  have := card_le_card hsub
  rw [card_biUnion hdisj] at this
  exact_mod_cast this

end Erdos456Final

#print axioms Erdos456Final.count_ge
