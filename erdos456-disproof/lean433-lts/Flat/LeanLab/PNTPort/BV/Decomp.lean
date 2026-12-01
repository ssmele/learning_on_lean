import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433
import Flat.LeanLab.HeathBrown1985.Statements
import Flat.LeanLab.PNTPort.LargeSieve.Basic
import Flat.LeanLab.PNTPort.LargeSieve.Dual
import Flat.LeanLab.PNTPort.LargeSieve.Farey
import Flat.LeanLab.PNTPort.LargeSieve.Parseval
import Flat.LeanLab.PNTPort.LargeSieve.Multiplicative
import Flat.LeanLab.PNTPort.BV.Characters
import Flat.LeanLab.PNTPort.BV.Vaughan

section

section
namespace LeanLab.PNTPort.BV
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
variable {q : ℕ} (x : ℝ) (u v : ℕ) (χ : DirichletCharacter ℂ q)
noncomputable def gV (v k : ℕ) : ℝ := ∑ d ∈ k.divisors, (if d ≤ v then (μ d : ℝ) else 0)
noncomputable def S1 : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((if n ≤ u then vonMangoldt n else 0 : ℝ) : ℂ) * χ (n : ZMod q)
noncomputable def S2 : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((∑ p ∈ n.divisorsAntidiagonal, ∑ y ∈ p.1.divisorsAntidiagonal,
    (if y.1 ≤ u ∧ y.2 ≤ v then vonMangoldt y.1 * (μ y.2 : ℝ) else 0) : ℝ) : ℂ) * χ (n : ZMod q)
noncomputable def S3 : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((∑ p ∈ n.divisorsAntidiagonal,
    (if p.1 ≤ v then (μ p.1 : ℝ) * Real.log p.2 else 0) : ℝ) : ℂ) * χ (n : ZMod q)
noncomputable def S4 : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ((∑ p ∈ n.divisorsAntidiagonal,
    (if u < p.1 ∧ v < p.2 then vonMangoldt p.1 * gV v p.2 else 0) : ℝ) : ℂ) * χ (n : ZMod q)
theorem psiChi_decomp (hv : 1 ≤ v) :
    psiChi x χ = S1 x u χ - S2 x u v χ + S3 x v χ - S4 x u v χ := by
  unfold psiChi S1 S2 S3 S4
  rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := (mem_Icc.1 hn).1
  have h := vaughan_identity u v hv n hn1
  rw [← sub_mul, ← add_mul, ← sub_mul]
  congr 1
  unfold gV
  exact_mod_cast h
end LeanLab.PNTPort.BV
end

end
