import Erdos456Work.Remainders

/-! Opens that were in scope at the end of `Erdos456Work.Sieve` (from the ported sieve sections). -/
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta


-- ===== C5.P3n: the AP error term

namespace Erdos456Final

open Erdos456Mertens

lemma Eap_le (y : ℝ) (hy : 3 ≤ y) :
    Real.exp (5832 * S ⌊y⌋₊) ≤ Real.exp (5832 * C2) * (1 + Real.log y) ^ 5832 := by
  have hY : 3 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hS := S_le ⌊y⌋₊ (by omega)
  have hY0 : (1 : ℝ) < ⌊y⌋₊ := by exact_mod_cast (by omega : 1 < ⌊y⌋₊)
  have hlY : 0 < Real.log (⌊y⌋₊ : ℝ) := Real.log_pos hY0
  have hlYy : Real.log (⌊y⌋₊ : ℝ) ≤ 1 + Real.log y := by
    have := Real.log_le_log (by linarith) (Nat.floor_le (by linarith) : (⌊y⌋₊ : ℝ) ≤ y)
    linarith
  calc Real.exp (5832 * S ⌊y⌋₊) ≤ Real.exp (5832 * (Real.log (Real.log ⌊y⌋₊) + C2)) := by
        apply Real.exp_le_exp.mpr; unfold C2; nlinarith
    _ = Real.exp (5832 * C2) * Real.log (⌊y⌋₊ : ℝ) ^ 5832 := by
        rw [mul_add, Real.exp_add, mul_comm, ← Real.log_rpow hlY, Real.exp_log (by positivity)]
        congr 1
        exact_mod_cast Real.rpow_natCast (Real.log (⌊y⌋₊ : ℝ)) 5832
    _ ≤ Real.exp (5832 * C2) * (1 + Real.log y) ^ 5832 := by gcongr

end Erdos456Final

#print axioms Erdos456Final.Eap_le
