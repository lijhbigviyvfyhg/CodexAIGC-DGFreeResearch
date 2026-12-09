import MaoLuKoszulBimodules

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt
noncomputable section
variable {k : Type} [CommRing k] {n : ℕ}

theorem shift_kernel_cell (hn : 0<n) (v : F k n) (hv : shift k n v=0) :
    v=cell (⟨0,hn⟩ : Fin n) (v ⟨0,hn⟩) := by
  funext j
  by_cases hj : j=⟨0,hn⟩
  · subst j
    simp [cell]
  · let l : Fin n := ⟨j.val-1,by omega⟩
    have hjpos : 0<j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hl : l.val+1<n := by dsimp [l]; omega
    have he := congrFun hv l
    change (if h : l.val+1<n then v ⟨l.val+1,h⟩ else 0)=0 at he
    rw [dif_pos hl] at he
    have hindex : (⟨l.val+1,hl⟩ : Fin n)=j := Fin.ext (by dsimp [l]; omega)
    rw [hindex] at he
    simpa [cell,Pi.single_apply,hj,Ne.symm hj] using he

theorem graded_shift_kernel_cell (hn : 0<n) (q : ℤ) (v : zVectorPiece k n q)
    (hv : shift k n v.val=0) :
    v=gradedCell q (⟨0,hn⟩ : Fin n) (coefficient q ⟨0,hn⟩ v) :=
  Subtype.ext (shift_kernel_cell hn v.val hv)

end
end MaoLuDoubleCentralizer
