import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433
import Flat.LeanLab.HeathBrown1985.Statements
import Flat.LeanLab.PNTPort.LargeSieve.Basic
import Flat.LeanLab.PNTPort.LargeSieve.Dual
import Flat.LeanLab.PNTPort.LargeSieve.Farey
import Flat.LeanLab.PNTPort.LargeSieve.Parseval
import Flat.LeanLab.PNTPort.LargeSieve.Multiplicative
import Flat.LeanLab.PNTPort.BV.Characters

section

section
namespace LeanLab.PNTPort.BV
open Finset Real
noncomputable def primSigma (Q : ℕ) : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
  (Icc 1 Q).sigma (fun d => (univ : Finset (DirichletCharacter ℂ d)).filter
    (fun χ => χ.IsPrimitive))
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ a : ℕ → ℕ,
    (∀ q, Nat.Coprime (a q) q) →
      ∑ q ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ B⌋₊,
        |HeathBrown1985.psi x q (a q) - x / q.totient| ≤ K * x / Real.log x ^ A
def LargeConductor : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C₁ B K : ℝ, 0 < B ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ p ∈ (primSigma ⌊Real.sqrt x / Real.log x ^ B⌋₊).filter
        (fun p => Real.log x ^ C₁ < p.1),
      ‖psiChi x p.2‖ / p.1.totient ≤ K * x / Real.log x ^ A
end LeanLab.PNTPort.BV
end

end
