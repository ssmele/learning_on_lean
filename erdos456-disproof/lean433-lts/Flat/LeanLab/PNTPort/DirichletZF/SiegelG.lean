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
import Flat.LeanLab.PNTPort.DirichletZF.ThreeFourOne
import Flat.LeanLab.PNTPort.StrongPNT.StrongPNT
import Flat.LeanLab.PNTPort.DirichletZF.Growth
import Flat.LeanLab.PNTPort.DirichletZF.LogDeriv
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFree
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFreeReal
import Flat.LeanLab.PNTPort.DirichletZF.Page
import Flat.LeanLab.PNTPort.DirichletZF.ZeroFreeAll
import Flat.LeanLab.PNTPort.DirichletZF.Exceptional
import Flat.LeanLab.PNTPort.DirichletZF.SiegelSign
import Flat.LeanLab.PNTPort.DirichletZF.SiegelTaylor

section

section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Topology Nat
variable {N : ℕ} [NeZero N]
noncomputable def zetaOne : ℂ → ℂ :=
  Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
lemma zetaOne_differentiable : Differentiable ℂ zetaOne := by
  rw [← differentiableOn_univ]
  refine (differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) univ_mem).mp ⟨?_, ?_⟩
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    refine (DifferentiableAt.differentiableWithinAt ?_)
    have hev : (fun s ↦ (s - 1) * riemannZeta s) =ᶠ[𝓝 z] zetaOne := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
      simp [zetaOne, Function.update_of_ne hw]
    exact (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1))).congr_of_eventuallyEq
      hev.symm
  · unfold zetaOne
    rw [continuousAt_update_same]
    exact riemannZeta_residue_one
lemma zetaOne_of_ne {s : ℂ} (hs : s ≠ 1) : zetaOne s = (s - 1) * riemannZeta s := by
  simp [zetaOne, Function.update_of_ne hs]
noncomputable def Pq (χ₁ χ₂ : DirichletCharacter ℂ N) : ℂ → ℂ := fun s ↦
  DirichletCharacter.LFunction χ₁ s * DirichletCharacter.LFunction χ₂ s *
    DirichletCharacter.LFunction (χ₁ * χ₂) s
lemma Pq_differentiable {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1)
    (h12 : χ₁ * χ₂ ≠ 1) : Differentiable ℂ (Pq χ₁ χ₂) := fun z ↦
  (((DirichletCharacter.differentiable_LFunction h1 z).mul
    (DirichletCharacter.differentiable_LFunction h2 z)).mul
    (DirichletCharacter.differentiable_LFunction h12 z))
noncomputable def Gq (χ₁ χ₂ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  dslope (fun s ↦ zetaOne s * Pq χ₁ χ₂ s) 1
lemma Gq_differentiable {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1)
    (h12 : χ₁ * χ₂ ≠ 1) : Differentiable ℂ (Gq χ₁ χ₂) := by
  rw [← differentiableOn_univ]
  unfold Gq
  rw [differentiableOn_dslope univ_mem]
  exact (zetaOne_differentiable.mul (Pq_differentiable h1 h2 h12)).differentiableOn
lemma Gq_eq (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) :
    Gq χ₁ χ₂ s = Fq χ₁ χ₂ s - Pq χ₁ χ₂ 1 / (s - 1) := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  unfold Gq
  rw [dslope_of_ne _ hs, slope_def_field, zetaOne_of_ne hs]
  have h1 : zetaOne 1 = 1 := by simp [zetaOne]
  rw [h1]
  simp only [Fq, Pq]
  field_simp
lemma iteratedDeriv_inv_sub_one (m : ℕ) {s : ℂ} (hs : s ≠ 1) :
    iteratedDeriv m (fun z : ℂ ↦ (z - 1)⁻¹) s = (-1) ^ m * (m ! : ℂ) * (s - 1) ^ (-(m + 1 : ℤ)) := by
  induction m generalizing s with
  | zero => simp [zpow_neg_one]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun z : ℂ ↦ (z - 1)⁻¹) =ᶠ[𝓝 s]
        fun z ↦ (-1) ^ m * (m ! : ℂ) * (z - 1) ^ (-(m + 1 : ℤ)) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun z : ℂ ↦ (z - 1) ^ (-(m + 1 : ℤ)))
        ((-(m + 1 : ℤ) : ℂ) * (s - 1) ^ (-(m + 1 : ℤ) - 1)) s := by
      have := (hasDerivAt_zpow (-(m + 1 : ℤ)) (s - 1) (Or.inl (sub_ne_zero.mpr hs))).comp s
        ((hasDerivAt_id s).sub_const 1)
      convert this using 1 <;> first | rfl | (funext x; simp) | (push_cast; ring)
    rw [(hd.const_mul ((-1) ^ m * (m ! : ℂ))).deriv]
    rw [show -((m + 1 : ℕ) + 1 : ℤ) = -(m + 1 : ℤ) - 1 by push_cast; ring]
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    ring
lemma iteratedDeriv_Gq_two {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1)
    (h12 : χ₁ * χ₂ ≠ 1) (m : ℕ) :
    iteratedDeriv m (Gq χ₁ χ₂) 2 =
      iteratedDeriv m (Fq χ₁ χ₂) 2 - Pq χ₁ χ₂ 1 * ((-1) ^ m * (m ! : ℂ)) := by
  have hne : ∀ᶠ z in 𝓝 (2 : ℂ), z ≠ 1 := isOpen_ne.mem_nhds (by norm_num)
  have hev : Gq χ₁ χ₂ =ᶠ[𝓝 (2 : ℂ)]
      fun z ↦ Fq χ₁ χ₂ z - Pq χ₁ χ₂ 1 * (z - 1)⁻¹ := by
    filter_upwards [hne] with z hz
    rw [Gq_eq χ₁ χ₂ hz, div_eq_mul_inv]
  rw [(hev.iteratedDeriv m).eq_of_nhds]

  set U : Set ℂ := {z | 1 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h2U : (2 : ℂ) ∈ U := by show (1 : ℝ) < (2 : ℂ).re; norm_num
  have hneU : ∀ z ∈ U, z ≠ 1 := by intro z hz h; simp [U, h] at hz
  have hdF : DifferentiableOn ℂ (Fq χ₁ χ₂) U := fun z hz ↦
    ((((differentiableAt_riemannZeta (hneU z hz)).mul
      (DirichletCharacter.differentiable_LFunction h1 z)).mul
      (DirichletCharacter.differentiable_LFunction h2 z)).mul
      (DirichletCharacter.differentiable_LFunction h12 z)).differentiableWithinAt
  have hFc : ContDiffAt ℂ m (Fq χ₁ χ₂) 2 :=
    (hdF.analyticAt (hUo.mem_nhds h2U)).contDiffAt
  have hdI : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1)⁻¹) U := fun z hz ↦
    (DifferentiableAt.inv (h := fun z : ℂ ↦ z - 1) (by fun_prop)
      (sub_ne_zero.mpr (hneU z hz))).differentiableWithinAt
  have hIc : ContDiffAt ℂ m (fun z : ℂ ↦ Pq χ₁ χ₂ 1 * (z - 1)⁻¹) 2 :=
    contDiffAt_const.mul (hdI.analyticAt (hUo.mem_nhds h2U)).contDiffAt
  rw [iteratedDeriv_fun_sub hFc hIc, iteratedDeriv_const_mul_field,
    iteratedDeriv_inv_sub_one m (by norm_num)]
  norm_num
end LeanLab.PNTPort.DirichletZF
end

end
