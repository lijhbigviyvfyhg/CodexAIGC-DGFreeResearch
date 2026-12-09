import MaoLuKoszulRestricted.RetractCells

namespace MaoLuKoszulRestricted
open CategoryTheory DGAlgebra
noncomputable section
variable {R : Type} [CommRing R] (A : DGAlgebra.Algebra R)

theorem compact_iff_retractCells_regular (X : Derived A) :
    MaoLuCompact.IsCompact.{1,1,0} X ↔ retractCells ((toDerived A).obj (regularModule A)) X :=
  ⟨MaoLuFiniteCells.every_compact_DG_finiteCell_retract A X,
    retractCells_compact (MaoLuTiltingAction.regularDerived_compact A)⟩

end
end MaoLuKoszulRestricted
