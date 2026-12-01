import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433
import Flat.LeanLab.PNTPort.StrongPNT.Auxiliary
import Flat.LeanLab.PNTPort.StrongPNT.MellinCalculus
import Flat.LeanLab.PNTPort.StrongPNT.Rectangle
import Flat.LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import Flat.LeanLab.PNTPort.StrongPNT.EulerMaclaurin
import Flat.LeanLab.PNTPort.StrongPNT.ZetaBounds
import Flat.LeanLab.PNTPort.StrongPNT.ZetaConj
import Flat.LeanLab.PNTPort.StrongPNT.Mathlib.Algebra.Notation.Support
import Flat.LeanLab.PNTPort.StrongPNT.SmoothExistence
import Flat.LeanLab.PNTPort.StrongPNT.MediumPNT
import Flat.LeanLab.PNTPort.PsiChi.SmoothedDirichlet
import Flat.LeanLab.PNTPort.PsiChi.Contour
import Flat.LeanLab.PNTPort.DirichletZF.ThreeFourOne
import Flat.LeanLab.PNTPort.StrongPNT.StrongPNT
import Flat.LeanLab.PNTPort.DirichletZF.Growth
import Flat.LeanLab.PNTPort.DirichletZF.LogDeriv
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFree
import Flat.LeanLab.PNTPort.DirichletZF.LogDerivStrip
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFreeReal
import Flat.LeanLab.PNTPort.DirichletZF.Page
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFreeAll
import Flat.LeanLab.PNTPort.DirichletZF.Exceptional
import Flat.LeanLab.PNTPort.PsiChi.Assembly
import Flat.LeanLab.PNTPort.DirichletZF.RealZero
import Flat.LeanLab.PNTPort.DirichletZF.SiegelSign
import Flat.LeanLab.PNTPort.DirichletZF.SiegelTaylor
import Flat.LeanLab.PNTPort.DirichletZF.SiegelG
import Flat.LeanLab.PNTPort.DirichletZF.SiegelBounds
import Flat.LeanLab.PNTPort.DirichletZF.Estermann
import Flat.LeanLab.PNTPort.DirichletZF.NearOne
import Flat.LeanLab.PNTPort.DirichletZF.SiegelPair
import Flat.LeanLab.PNTPort.DirichletZF.SiegelSigns
import Flat.LeanLab.PNTPort.DirichletZF.SiegelLift
import Flat.LeanLab.PNTPort.DirichletZF.Siegel

section

section
open Complex
namespace LeanLab.PNTPort.PsiChi
open LeanLab.PNTPort.DirichletZF
theorem zeros_classical_or_siegel (ε : ℝ) (hε : 0 < ε) : ∃ c cS : ℝ, 0 < c ∧ 0 < cS ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ ρ : ℂ,
      DirichletCharacter.LFunction χ ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) ∨ ρ.re ≤ 1 - cS * (N : ℝ) ^ (-ε) := by
  obtain ⟨c, c', hc, hc', hreg⟩ := zero_free_region_real
  obtain ⟨cs, hcs, hsieg⟩ := siegel_zero ε hε
  refine ⟨c, cs * (8 : ℝ) ^ (-ε), hc, by positivity, fun N _ χ hχ ρ hρ ↦ ?_⟩
  rcases (hreg N χ hχ).1 ρ hρ with h | ⟨-, -, hsq, him⟩
  · exact Or.inl h
  right
  have hρr : ρ = ((ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have hβ1 : ρ.re ≤ 1 := by
    by_contra hcon; push_neg at hcon
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcon.le hρ
  have hdvd : N ∣ 8 * N := Dvd.intro_left 8 rfl
  haveI : NeZero (8 * N) := ⟨by have := NeZero.ne N; omega⟩
  have h8 : 8 ≤ 8 * N := by have := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N); omega
  have hz : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hdvd χ) (ρ.re : ℂ) = 0 := by
    rw [L_lift hdvd hχ, ← hρr, hρ, zero_mul]
  have key := hsieg (8 * N) h8 (DirichletCharacter.changeLevel hdvd χ) (lift_ne_one hdvd hχ)
    (lift_sq hdvd hsq) ρ.re hβ1 hz
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have e : ((8 * N : ℕ) : ℝ) ^ (-ε) = (8 : ℝ) ^ (-ε) * (N : ℝ) ^ (-ε) := by
    push_cast; rw [Real.mul_rpow (by norm_num) hN.le]
  rw [e] at key
  linarith
end LeanLab.PNTPort.PsiChi
end

end
