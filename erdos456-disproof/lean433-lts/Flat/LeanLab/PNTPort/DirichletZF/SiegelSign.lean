import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433

section

section
namespace LeanLab.PNTPort.DirichletZF
open Filter Topology
open scoped ComplexOrder
theorem sign_of_logDeriv {F Q : ℂ → ℂ} {x : ℂ} (hF : AnalyticAt ℂ F x) (hQ : AnalyticAt ℂ Q x)
    (hd : deriv F =ᶠ[𝓝 x] fun z ↦ -(F z * Q z)) (h0 : 0 ≤ F x)
    (hQs : ∀ j : ℕ, 0 ≤ (-1) ^ j * iteratedDeriv j Q x) :
    ∀ m : ℕ, 0 ≤ (-1) ^ m * iteratedDeriv m F x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simpa using h0
    have hstep : iteratedDeriv (m + 1) F x = -iteratedDeriv m (fun z ↦ F z * Q z) x := by
      rw [iteratedDeriv_succ', (hd.iteratedDeriv m).eq_of_nhds]
      rw [show (fun z ↦ -(F z * Q z)) = -(fun z ↦ F z * Q z) by rfl, iteratedDeriv_neg]
    have hmul : iteratedDeriv m (fun z ↦ F z * Q z) x = ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i F x * iteratedDeriv (m - i) Q x := by
      have := iteratedDeriv_mul (n := m) (hF.contDiffAt) (hQ.contDiffAt)
      simpa [Pi.mul_def] using this
    rw [hstep, hmul]
    have : (-1 : ℂ) ^ (m + 1) * -∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i F x * iteratedDeriv (m - i) Q x =
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * ((-1) ^ i * iteratedDeriv i F x) *
          ((-1) ^ (m - i) * iteratedDeriv (m - i) Q x) := by
      rw [show ∀ a : ℂ, (-1 : ℂ) ^ (m + 1) * -a = (-1) ^ m * a from fun a ↦ by ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have : (-1 : ℂ) ^ m = (-1) ^ i * (-1) ^ (m - i) := by
        rw [← pow_add, Nat.add_sub_cancel' him]
      rw [this]; ring
    rw [this]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _) (ih i (by omega))) (hQs _)
end LeanLab.PNTPort.DirichletZF
end

end
