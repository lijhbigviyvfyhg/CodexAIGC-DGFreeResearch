import MaoLuKoszulFunctors.KoszulRegularImages
import MaoLuKoszulFunctors.RestrictionKInjective
import MaoLuKoszulFunctors.InjectiveHomModels

namespace MaoLuKoszulFunctors
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuDG MaoLuResolution MaoLuExt MaoLuInvariants MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section

theorem koszulOppositeTarget1_isKInjective (k : Type) [Field k] :
    IsKInjective (leftUnderlying (oppositeBimodule (koszulBimodule1 k))) :=
  isKInjective_moduleIso
    ((resolutionRightAsLeftIso (semiFree1 k) (zeroEndPresentation1 k).toAlgHom).symm ≪≫
      (oppositeBimodule_leftIso (koszulBimodule1 k)).symm)
    (isKInjective_restrictionIso (MaoLuRightActions.constantOppositeIso (R := k) (S := Truncated k 3))
      _ (resolutionExt1_isKInjective (k := k)))

theorem koszulOppositeTarget2_isKInjective (k : Type) [Field k] :
    IsKInjective (leftUnderlying (oppositeBimodule (koszulBimodule2 k))) :=
  isKInjective_moduleIso
    ((resolutionRightAsLeftIso (semiFree2 k) (zeroEndPresentation2 k).toAlgHom).symm ≪≫
      (oppositeBimodule_leftIso (koszulBimodule2 k)).symm)
    (isKInjective_restrictionIso (MaoLuRightActions.constantOppositeIso (R := k) (S := Truncated k 4))
      _ (resolutionExt2_isKInjective (k := k)))

def koszulReverseResidueModel1 (k : Type) [Field k] :
    (derivedHomOpFunctor (oppositeBimodule (koszulBimodule1 k))).obj
      (Opposite.op ((toDerived (opposite (constantAlgebra (R := k) (Truncated k 3)))).obj
        ((restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := Truncated k 3)).hom).obj
          (residueDGModule constant3)))) ≅
      (toDerived (opposite (opposite (dgAlgebra (data1 k))))).obj
        (homOpGradedAction (oppositeBimodule (koszulBimodule1 k))
          ((restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := Truncated k 3)).hom).obj
            (residueDGModule constant3))).toModule :=
  derivedHomOpOnInjective (oppositeBimodule (koszulBimodule1 k))
    (koszulOppositeTarget1_isKInjective k) _

def koszulReverseResidueModel2 (k : Type) [Field k] :
    (derivedHomOpFunctor (oppositeBimodule (koszulBimodule2 k))).obj
      (Opposite.op ((toDerived (opposite (constantAlgebra (R := k) (Truncated k 4)))).obj
        ((restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := Truncated k 4)).hom).obj
          (residueDGModule constant4)))) ≅
      (toDerived (opposite (opposite (dgAlgebra (data2 k))))).obj
        (homOpGradedAction (oppositeBimodule (koszulBimodule2 k))
          ((restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := Truncated k 4)).hom).obj
            (residueDGModule constant4))).toModule :=
  derivedHomOpOnInjective (oppositeBimodule (koszulBimodule2 k))
    (koszulOppositeTarget2_isKInjective k) _

end
end MaoLuKoszulFunctors
