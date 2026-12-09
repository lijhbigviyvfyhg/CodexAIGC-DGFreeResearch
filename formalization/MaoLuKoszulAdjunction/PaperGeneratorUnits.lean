import MaoLuKoszulAdjunction.PaperAdjunction
import MaoLuKoszulAdjunction.AdjunctionUnitTransport
import MaoLuKoszulBidual.PaperCanonicalBidual

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
open MaoLuDG MaoLuExt MaoLuInvariants MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section

theorem koszulDerivedUnitRegular1_isIso (k : Type) [Field k] :
    IsIso ((koszulDerivedHomAdjunction1 k).unit.app
      ((toDerived (dgAlgebra (data1 k))).obj (regularModule (dgAlgebra (data1 k))))) :=
  adjunction_comp_equivalence_unit_isIso (existingDerivedHomAdjunction (koszulBimodule1 k))
    (constantOppositeDerived (k := k) (E := Truncated k 3)).op _
    (existingDerivedHomUnitOnProjective_isIso (koszulBimodule1 k)
      (koszulOppositeTarget1_isKInjective k) _ (isKProjective_regularModule _)
      (canonicalBidualRegular1_quasiIso k))

theorem koszulDerivedUnitRegular2_isIso (k : Type) [Field k] :
    IsIso ((koszulDerivedHomAdjunction2 k).unit.app
      ((toDerived (dgAlgebra (data2 k))).obj (regularModule (dgAlgebra (data2 k))))) :=
  adjunction_comp_equivalence_unit_isIso (existingDerivedHomAdjunction (koszulBimodule2 k))
    (constantOppositeDerived (k := k) (E := Truncated k 4)).op _
    (existingDerivedHomUnitOnProjective_isIso (koszulBimodule2 k)
      (koszulOppositeTarget2_isKInjective k) _ (isKProjective_regularModule _)
      (canonicalBidualRegular2_quasiIso k))

/-- The actual inverse-side residue counit follows from the derived
adjunction triangle identity and the actual regular-to-residue image. -/
theorem koszulDerivedCounitResidue1_isIso (k : Type) [Field k] :
    IsIso ((koszulDerivedHomAdjunction1 k).counit.app
      (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
        (residueDGModule constant3)))) :=
  adjunction_counit_isoImage_isIso (koszulDerivedHomAdjunction1 k) _ _
    (koszulDerivedUnitRegular1_isIso k) (koszulHomRegularImage1 k).symm.op

theorem koszulDerivedCounitResidue2_isIso (k : Type) [Field k] :
    IsIso ((koszulDerivedHomAdjunction2 k).counit.app
      (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
        (residueDGModule constant4)))) :=
  adjunction_counit_isoImage_isIso (koszulDerivedHomAdjunction2 k) _ _
    (koszulDerivedUnitRegular2_isIso k) (koszulHomRegularImage2 k).symm.op

end
end MaoLuKoszulAdjunction
