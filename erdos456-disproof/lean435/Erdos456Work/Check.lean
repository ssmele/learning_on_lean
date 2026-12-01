import Erdos456Work.MainTheorem

open Filter Topology

open scoped Classical in
/-- The formal-conjectures statement of Erdős 456 (i), written with fully qualified names. -/
def FCStatement : Prop :=
  Tendsto (fun N ↦ (Nat.count (fun n ↦
      sInf { k | 0 < k ∧ n ∣ Nat.totient k } < sInf { k | Nat.Prime k ∧ Nat.ModEq n k 1 }) N : ℝ) /
    (N : ℝ)) atTop (𝓝 1)

theorem FC_eq : FCStatement = Erdos456Final.Statement_i := rfl

theorem erdos_456_parts_i_disproved : ¬ FCStatement := by
  rw [FC_eq]; exact Erdos456Final.erdos_456_parts_i_false

#print axioms erdos_456_parts_i_disproved
