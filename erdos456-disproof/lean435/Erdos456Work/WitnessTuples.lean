import Erdos456Work.WitnessInner

/-! Opens that were in scope at the end of `Erdos456Work.Sieve` (from the ported sieve sections). -/
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
open Real Aux BoundingSieve
open scoped Classical SelbergSieve
open SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction.zeta


-- ===== C5.P3h: witness deletion, assembly

namespace Erdos456Final

open Finset Erdos456 Erdos456Goldfeld Erdos456Avg Erdos456Mertens

/-- Per-`b` tuple bound. -/
lemma W_card_le (M0 M1 : ℝ) (b B X : ℕ) (hb : 1 ≤ b) (hbB : b ≤ B) :
    ((Wset M0 M1 b X).card : ℝ) ≤
      ∑ s ∈ (Icc 1 (Nat.sqrt X)).filter (Reg M0 M1), ∑ g ∈ s.divisors.filter (· < s),
        ∑ u ∈ (Icc 1 B).filter (fun u ↦ u * m (s / g) < b * (s / g)), (cnt3 (g * u) (b * s) (X / s + 1) : ℝ) := by
  classical
  set T := ((Icc 1 (Nat.sqrt X)).filter (Reg M0 M1)).sigma (fun s ↦
    (s.divisors.filter (· < s)).sigma (fun g ↦
      ((Icc 1 B).filter (fun u ↦ u * m (s / g) < b * (s / g))).sigma (fun u ↦
        (range (X / s + 1)).filter (fun P ↦ P.Prime ∧ (g * u * P + 1).Prime ∧ (b * s * P + 1).Prime))))
  have hsub : Wset M0 M1 b X ⊆ T.image (fun x ↦ x.2.2.2 * x.1) := by
    intro n hn
    simp only [Wset, mem_filter] at hn
    obtain ⟨hG, hreg, g, u, hgs, hglt, hu1, hpr, hlt⟩ := hn
    obtain ⟨hn2, hPp, hns, hs0, hPX, hbs, hnX, hss⟩ := G_structure hb hG
    have hbn : (b * n + 1).Prime := by
      simp only [Gset, Qset, mem_filter] at hG; exact hG.1.2.2
    set s := sn n with hsdef
    set P := Pn n with hPdef
    have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgs hs0
    have hsg : s = g * (s / g) := (Nat.mul_div_cancel' hgs).symm
    have hd1 : 1 ≤ s / g := Nat.div_pos (Nat.le_of_dvd hs0 hgs) hg0
    have hcond : u * m (s / g) < b * (s / g) := by
      have : g * (u * m (s / g)) < g * (b * (s / g)) := by
        calc g * (u * m (s / g)) = g * u * m (s / g) := by ring
          _ < b * s := hlt
          _ = g * (b * (s / g)) := by conv_lhs => rw [hsg]
                                      ring
      exact Nat.lt_of_mul_lt_mul_left this
    have huB : u ≤ B := by
      have hmd : s / g ≤ m (s / g) := Erdos456D.le_m hd1
      have : u * (s / g) < b * (s / g) := lt_of_le_of_lt (Nat.mul_le_mul_left u hmd) hcond
      have : u < b := Nat.lt_of_mul_lt_mul_right this
      omega
    apply mem_image.mpr
    refine ⟨⟨s, g, u, P⟩, ?_, ?_⟩
    · simp only [T, mem_sigma, mem_filter, mem_Icc, Nat.mem_divisors, mem_range]
      refine ⟨⟨⟨hs0, Nat.le_sqrt.mpr hss.le⟩, hreg⟩, ⟨⟨hgs, by omega⟩, hglt⟩, ⟨⟨hu1, huB⟩, hcond⟩, ?_, hPp, hpr, ?_⟩
      · have : P * s < X := by rw [hPdef, hsdef, Pn, sn, ← hns]; exact hnX
        have : P ≤ X / s := (Nat.le_div_iff_mul_le hs0).mpr this.le
        omega
      · have e : b * s * P = b * n := by
          rw [hsdef, hPdef, Pn, sn, mul_assoc, mul_comm (n / Erdos456D.Pmax n), ← hns]
        rw [e]; exact hbn
    · simp only [hPdef, hsdef, Pn, sn]; exact hns.symm
  have hcard := (card_le_card hsub).trans card_image_le
  simp only [T, Finset.card_sigma] at hcard
  simp only [cnt3]
  exact_mod_cast hcard

/-- `Σ_{g ∣ s, g < s} (s/g)/m(s/g) = Φ(s)`. -/
lemma sum_div_m_eq_Phi (s : ℕ) (hs : 1 ≤ s) :
    ∑ g ∈ s.divisors.filter (· < s), ((s / g : ℕ) : ℝ) / m (s / g) = Erdos456E.Phi s := by
  classical
  unfold Erdos456E.Phi
  rw [sum_filter, sum_filter]
  have h := Nat.sum_div_divisors s (fun d ↦ if 1 < d then (d : ℝ) / m d else 0)
  rw [← h]
  apply sum_congr rfl
  intro g hg
  obtain ⟨hgs, _⟩ := Nat.mem_divisors.mp hg
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgs hs
  have : g < s ↔ 1 < s / g := by
    constructor
    · intro h
      rw [Nat.lt_div_iff_mul_lt' hgs]; omega
    · intro h
      by_contra hc; push_neg at hc
      have : s / g ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hg0]; nlinarith
      omega
  by_cases h1 : g < s
  · rw [if_pos h1, if_pos (this.mp h1)]
  · rw [if_neg h1, if_neg (fun h' ↦ h1 (this.mpr h'))]

end Erdos456Final

#print axioms Erdos456Final.W_card_le
#print axioms Erdos456Final.sum_div_m_eq_Phi
