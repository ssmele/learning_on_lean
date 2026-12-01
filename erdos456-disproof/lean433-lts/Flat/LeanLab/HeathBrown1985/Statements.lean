import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433

section

section
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
local instance oma_propDecidable_1 (p : Prop) : Decidable p := Classical.propDecidable p
def psi (x : ℝ) (k l : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), Λ n
def SiegelWalfisz : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ A →
      |psi x k l - x / (Nat.totient k : ℝ)| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))
end LeanLab.HeathBrown1985
end
end

end
