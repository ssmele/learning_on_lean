import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433
import Flat.LeanLab.HeathBrown1985.Statements

section

section
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt
local instance oma_propDecidable_2 (p : Prop) : Decidable p := Classical.propDecidable p
theorem sum_inv_Icc_le_log (n : ℕ) : ∑ j ∈ Icc 1 n, (j : ℝ)⁻¹ ≤ 1 + Real.log n := by
  have := harmonic_le_one_add_log n
  simpa [harmonic_eq_sum_Icc] using this
end LeanLab.HeathBrown1985
end
end

end
