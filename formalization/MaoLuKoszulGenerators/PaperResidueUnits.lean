import MaoLuKoszulGenerators.CounterUnitRegular
import MaoLuKoszulGenerators.PaperForwardResidue
import MaoLuKoszulPerfect.PaperCompactUnits
import MaoLuKoszulRestricted.PaperAdjunctionExact

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulAdjunction MaoLuKoszulPerfect MaoLuKoszulBimodules
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual
noncomputable section

theorem koszulCanonicalUnitResidue1_isIso (k : Type) [Field k] :
    IsIso ((koszulDerivedHomAdjunction1 k).unit.app ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))) := by
  have hP := existingDerivedUnit_isIso_of_hybrid (koszulBimodule1 k) ((toDerived (dgAlgebra (data1 k))).obj (leftUnderlying (koszulBimodule1 k)))
    (derivedHomUnitOnProjective_isIso (koszulBimodule1 k) (koszulOppositeTarget1_isKInjective k)
      (leftUnderlying (koszulBimodule1 k)) (koszulLeft_isKProjective1 k)
      (bidualEvaluation_left_quasiIso (koszulBimodule1 k) (koszulOppositeTarget1_isKInjective k)
        (koszulRightActionUnit1_quasiIso k)))
  have hP' := adjunction_comp_equivalence_unit_isIso (existingDerivedHomAdjunction (koszulBimodule1 k))
    (constantOppositeDerived (k := k) (E := Truncated k 3)).op _ hP
  exact (NatTrans.isIso_app_iff_of_iso (koszulDerivedHomAdjunction1 k).unit
    (koszulLeftResolutionDerivedIso1 k)).1 hP'

theorem koszulCanonicalCounitRegular1_isIso (k : Type) [Field k] :
    IsIso ((koszulDerivedHomAdjunction1 k).counit.app
      (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj (regularModule (constantAlgebra (R := k) (Truncated k 3)))))) :=
  adjunction_counit_isoImage_isIso (koszulDerivedHomAdjunction1 k) _ _
    (koszulCanonicalUnitResidue1_isIso k) (koszulHomResidueImage1 k).symm.op

theorem koszulCanonicalUnitResidue2_isIso (k : Type) [Field k] :
    IsIso ((koszulDerivedHomAdjunction2 k).unit.app ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))) := by
  have hP := existingDerivedUnit_isIso_of_hybrid (koszulBimodule2 k) ((toDerived (dgAlgebra (data2 k))).obj (leftUnderlying (koszulBimodule2 k)))
    (derivedHomUnitOnProjective_isIso (koszulBimodule2 k) (koszulOppositeTarget2_isKInjective k)
      (leftUnderlying (koszulBimodule2 k)) (koszulLeft_isKProjective2 k)
      (bidualEvaluation_left_quasiIso (koszulBimodule2 k) (koszulOppositeTarget2_isKInjective k)
        (koszulRightActionUnit2_quasiIso k)))
  have hP' := adjunction_comp_equivalence_unit_isIso (existingDerivedHomAdjunction (koszulBimodule2 k))
    (constantOppositeDerived (k := k) (E := Truncated k 4)).op _ hP
  exact (NatTrans.isIso_app_iff_of_iso (koszulDerivedHomAdjunction2 k).unit
    (koszulLeftResolutionDerivedIso2 k)).1 hP'

theorem koszulCanonicalCounitRegular2_isIso (k : Type) [Field k] :
    IsIso ((koszulDerivedHomAdjunction2 k).counit.app
      (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj (regularModule (constantAlgebra (R := k) (Truncated k 4)))))) :=
  adjunction_counit_isoImage_isIso (koszulDerivedHomAdjunction2 k) _ _
    (koszulCanonicalUnitResidue2_isIso k) (koszulHomResidueImage2 k).symm.op

end
end MaoLuKoszulGenerators
