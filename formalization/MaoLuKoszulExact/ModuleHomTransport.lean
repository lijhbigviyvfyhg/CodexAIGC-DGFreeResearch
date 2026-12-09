import MaoLuKoszulExact.ShiftCancelComponents
import DGAlgebra.ModuleCochainShiftLeft

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem moduleHomTransport_leftShift {N P : LeftModule A} {q : ℤ}
    (z : aLinearCochains N P q) (a t : ℤ) (ht : q+a=t) (t' : ℤ) (h : t=t') :
    ((moduleHomComplex (shiftModule N a) P).XIsoOfEq h).hom (moduleCochainLeftShift z a t ht) =
      moduleCochainLeftShift z a t' (ht.trans h) := by
  subst t'
  rfl

end
end MaoLuKoszulExact
