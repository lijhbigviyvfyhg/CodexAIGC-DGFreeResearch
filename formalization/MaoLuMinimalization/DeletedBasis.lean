import MaoLuMinimalization.KernelBasis

namespace MaoLuMinimalization
open Module
noncomputable section

def deletedFinEquiv {n : ℕ} (i : Fin n) : {j : Fin n // j≠i} ≃ Fin (n-1) := by
  classical
  refine (Fintype.equivFin _).trans (finCongr ?_)
  rw [Fintype.card_subtype_compl (fun j : Fin n => j=i)]
  haveI : Unique {j : Fin n // j=i} := {
    default := ⟨i,rfl⟩
    uniq j := Subtype.ext j.property }
  simp

end
end MaoLuMinimalization
