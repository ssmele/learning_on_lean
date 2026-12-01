import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433
import Flat.LeanLab.PNTPort.LargeSieve.Basic
import Flat.LeanLab.PNTPort.LargeSieve.Dual
import Flat.LeanLab.PNTPort.LargeSieve.Farey

section

section
namespace LeanLab.PNTPort.LargeSieve
open Complex Finset Real
lemma dist0_eq_zero_iff {x : ℝ} : dist0 x = 0 ↔ x = round x := by
  unfold dist0; rw [abs_eq_zero, sub_eq_zero]
lemma int_dvd_of_e_eq_one {k : ℤ} {q : ℕ} (hq : 0 < q) (h : e (k / q) = 1) :
    (q : ℤ) ∣ k := by
  have h4 := four_dist0_le ((k : ℝ) / q)
  rw [h, sub_self, norm_zero] at h4
  have h0 : dist0 ((k : ℝ) / q) = 0 := le_antisymm (by linarith) (dist0_nonneg _)
  rw [dist0_eq_zero_iff] at h0
  refine ⟨round ((k : ℝ) / q), ?_⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have : (k : ℝ) = q * round ((k : ℝ) / q) := by
    rw [← h0]; field_simp
  exact_mod_cast this
lemma sum_e_mul_div (k : ℤ) {q : ℕ} (hq : 0 < q) :
    ∑ c ∈ range q, e (k * c / q) = if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have : ∀ c ∈ range q, e (((q : ℤ) * t : ℤ) * c / q) = 1 := by
      intro c _
      rw [show (((q : ℤ) * t : ℤ) : ℝ) * c / q = ((t * c : ℤ) : ℝ) by
        push_cast; field_simp]
      exact e_int _
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hne : e (k / q) ≠ 1 := fun h => hdvd (int_dvd_of_e_eq_one hq h)
    have hpow : ∀ c ∈ range q, e (k * c / q) = e (k / q) ^ c := by
      intro c _
      rw [← e_nat_mul]; congr 1; ring
    rw [sum_congr rfl hpow, geom_sum_eq hne, ← e_nat_mul,
      show (q : ℝ) * (k / q) = ((k : ℤ) : ℝ) by field_simp, e_int, sub_self, zero_div]
lemma ofReal_normSq_sum {α : Type*} (I : Finset α) (f : α → ℂ) :
    ((‖∑ n ∈ I, f n‖ ^ 2 : ℝ) : ℂ) = ∑ n ∈ I, ∑ m ∈ I, f n * (starRingEnd ℂ) (f m) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
end LeanLab.PNTPort.LargeSieve
end

end
