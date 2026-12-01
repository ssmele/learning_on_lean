import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433
import Flat.Erdos456Work.Sieve
import Flat.LeanLab.HeathBrown1985.Statements
import Flat.LeanLab.PNTPort.LargeSieve.Basic
import Flat.LeanLab.PNTPort.LargeSieve.Dual
import Flat.LeanLab.PNTPort.LargeSieve.Farey
import Flat.LeanLab.PNTPort.LargeSieve.Parseval
import Flat.LeanLab.PNTPort.LargeSieve.Multiplicative
import Flat.LeanLab.PNTPort.BV.Characters
import Flat.LeanLab.PNTPort.BV.Statements
import Flat.LeanLab.PNTPort.BV.Helpers
import Flat.LeanLab.PNTPort.BVMax.Grid
import Flat.LeanLab.PNTPort.BVMax.Primes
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
import Flat.LeanLab.PNTPort.PsiChi.ZeroHyp
import Flat.LeanLab.PNTPort.PsiChi.Unsmooth
import Flat.LeanLab.PNTPort.StrongPNT.Bridge
import Flat.LeanLab.PNTPort.PsiChi.Final
import Flat.LeanLab.PNTPort.PsiChi.SiegelWalfisz
import Flat.LeanLab.HeathBrown1985.Elementary
import Flat.LeanLab.HeathBrown1985.DivMoments
import Flat.LeanLab.PNTPort.BV.Assembly
import Flat.LeanLab.PNTPort.BV.Vaughan
import Flat.LeanLab.PNTPort.BV.Decomp
import Flat.LeanLab.PNTPort.BV.PolyaVinogradov
import Flat.LeanLab.PNTPort.BV.TypeI
import Flat.LeanLab.PNTPort.BV.S4Blocks
import Flat.LeanLab.PNTPort.BV.TypeIIAux
import Flat.LeanLab.PNTPort.LargeSieve.Bilinear
import Flat.LeanLab.PNTPort.Perron.Sinc
import Flat.LeanLab.PNTPort.Perron.Cutoff
import Flat.LeanLab.PNTPort.BV.Hyperbolic
import Flat.LeanLab.PNTPort.BV.TypeII
import Flat.LeanLab.PNTPort.BV.LCAux
import Flat.LeanLab.PNTPort.BV.LargeConductorProof
import Flat.LeanLab.PNTPort.BV.FromSW
import Flat.LeanLab.PNTPort.PsiChi.Unconditional
import Flat.LeanLab.PNTPort.BVMax.Uncond
import Flat.LeanLab.PNTPort.BVMax.PrimesUncond
import Flat.Erdos456Work.Goldfeld
import Flat.Erdos456Work.Reduction

section

noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta
namespace Erdos456Final
open Finset Erdos456 Erdos456Goldfeld
def Pn (n : ℕ) : ℕ := Erdos456D.Pmax n
def sn (n : ℕ) : ℕ := n / Erdos456D.Pmax n
def Reg (M0 M1 : ℝ) (s : ℕ) : Prop := Erdos456E.Phi s ≤ M0 ∧ Erdos456Avg.U s ≤ M1
def Eset (b X : ℕ) : Finset ℕ := (Gset b X).filter (fun n ↦ ∃ i, 1 ≤ i ∧ i < b ∧ (i * n + 1).Prime)
def Iset (M0 M1 : ℝ) (b X : ℕ) : Finset ℕ := (Gset b X).filter (fun n ↦ ¬ Reg M0 M1 (sn n))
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
end

end
