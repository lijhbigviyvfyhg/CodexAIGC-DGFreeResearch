import MaoLuKoszulAdjunction.TriangleIdentities
import Mathlib.CategoryTheory.Adjunction.Basic

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- Actual contravariant Hom adjunction with full signed algebra actions. -/
def strictHomAdjunction (M : Bimod A B) :
    (homOpContravariant M).rightOp ⊣ strictReverseHomFunctor M where
  unit := strictHomUnit M
  counit := strictHomCounit M
  left_triangle_components N := by
    apply Quiver.Hom.unop_inj
    exact homLeftTriangle M N
  right_triangle_components L := homRightTriangle M L.unop

end
end MaoLuKoszulAdjunction
