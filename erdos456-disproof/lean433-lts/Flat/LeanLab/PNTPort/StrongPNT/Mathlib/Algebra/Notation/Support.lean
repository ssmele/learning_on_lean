import FormalConjectures.ErdosProblems.«456»
import Flat.Compat433

section

section
namespace Function
variable {α : Type*} [Zero α]
theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp
theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id
end Function
end

end
