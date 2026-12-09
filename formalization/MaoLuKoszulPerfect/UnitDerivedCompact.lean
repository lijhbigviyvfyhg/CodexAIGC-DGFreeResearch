import MaoLuKoszulPerfect.UnitDerivedFiniteCell
import MaoLuKoszulPerfect.RetractIsoComponents
import MaoLuFiniteCells.DGFiniteRetract

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulAdjunction
noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}
  [HasDerivedCategory.{1} (ModuleCat.{0} R)]

/-- Actual finite-cell retracts of compact modules extend the canonical
derived evaluation isomorphism from the regular module to every compact module. -/
theorem derivedUnit_compact (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    (hη : IsQuasiIso (bidualEvaluation M (regularModule A)))
    (X : Derived A) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    IsIso ((derivedHomAdjunction M).unit.app X) := by
  obtain ⟨Y,hY,j,r,hjr⟩ := MaoLuFiniteCells.every_compact_DG_finiteCell_retract A X hX
  exact componentIso_of_retract (derivedHomAdjunction M).unit j r hjr
    (derivedUnit_finiteCell M hM hη hY)

end
end MaoLuKoszulPerfect

