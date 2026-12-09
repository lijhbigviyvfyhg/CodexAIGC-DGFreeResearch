import MaoLuKoszulGenerators.ResolutionRightAction
import MaoLuKoszulGenerators.PaperReverseRegular
import MaoLuKoszulFunctors.DerivedHomModels

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBimodules MaoLuKoszulDual
open MaoLuDG MaoLuResolution MaoLuExt
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]

def constantOppositeRegularImage :
    (constantOppositeDerived (k := k) (E := E)).functor.obj
        ((toDerived (opposite (constantAlgebra (R := k) E))).obj
          (regularModule (opposite (constantAlgebra (R := k) E)))) ≅
      (toDerived (constantAlgebra (R := k) E)).obj (regularModule (constantAlgebra (R := k) E)) :=
  (quasiIsoStrictDerivedFactors (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).inv
    (by infer_instance)).app _ ≪≫
      (toDerived (constantAlgebra (R := k) E)).mapIso
        (regularRestrictionIso (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).symm).symm

def koszulLeftResolutionDerivedIso1 (k : Type) [Field k] :
    (toDerived (dgAlgebra (data1 k))).obj (leftUnderlying (koszulBimodule1 k)) ≅ (toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)) :=
  (toDerived (dgAlgebra (data1 k))).mapIso
    (resolutionBimodule_leftIso (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) ≪≫
      resolutionDerivedIso1 k

theorem koszulLeft_isKProjective1 (k : Type) [Field k] : IsKProjective (leftUnderlying (koszulBimodule1 k)) :=
  vectorModule_isKProjective (semiFree1 k)

def koszulRightActionDerivedIso1 (k : Type) [Field k] :
    (toDerived (opposite (constantAlgebra (R := k) (Truncated k 3)))).obj (regularModule (opposite (constantAlgebra (R := k) (Truncated k 3)))) ≅
      (toDerived (opposite (constantAlgebra (R := k) (Truncated k 3)))).obj (homOpGradedAction (koszulBimodule1 k) (leftUnderlying (koszulBimodule1 k))).toModule := by
  letI : IsIso ((toDerived (opposite (constantAlgebra (R := k) (Truncated k 3)))).map (rightActionUnit (koszulBimodule1 k))) :=
    (toDerived_map_isIso_iff _ _).2 (koszulRightActionUnit1_quasiIso k)
  exact asIso ((toDerived (opposite (constantAlgebra (R := k) (Truncated k 3)))).map (rightActionUnit (koszulBimodule1 k)))

/-- The actual derived Hom of the original A1 residue module is the regular Ext module,
via the full opposite-Ext-linear formality quasi-isomorphism. -/
def koszulHomResidueImage1 (k : Type) [Field k] :
    (koszulHomFunctor1 k).obj (Opposite.op ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))) ≅
      (toDerived (constantAlgebra (R := k) (Truncated k 3))).obj (regularModule (constantAlgebra (R := k) (Truncated k 3))) :=
  (koszulHomFunctor1 k).mapIso (koszulLeftResolutionDerivedIso1 k).op ≪≫
    (constantOppositeDerived (k := k) (E := Truncated k 3)).functor.mapIso
      (derivedHomOpOnProjective (koszulBimodule1 k) (leftUnderlying (koszulBimodule1 k)) (koszulLeft_isKProjective1 k)) ≪≫
        (constantOppositeDerived (k := k) (E := Truncated k 3)).functor.mapIso
          (koszulRightActionDerivedIso1 k).symm ≪≫
            constantOppositeRegularImage

def koszulLeftResolutionDerivedIso2 (k : Type) [Field k] :
    (toDerived (dgAlgebra (data2 k))).obj (leftUnderlying (koszulBimodule2 k)) ≅ (toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)) :=
  (toDerived (dgAlgebra (data2 k))).mapIso
    (resolutionBimodule_leftIso (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) ≪≫
      resolutionDerivedIso2 k

theorem koszulLeft_isKProjective2 (k : Type) [Field k] : IsKProjective (leftUnderlying (koszulBimodule2 k)) :=
  vectorModule_isKProjective (semiFree2 k)

def koszulRightActionDerivedIso2 (k : Type) [Field k] :
    (toDerived (opposite (constantAlgebra (R := k) (Truncated k 4)))).obj (regularModule (opposite (constantAlgebra (R := k) (Truncated k 4)))) ≅
      (toDerived (opposite (constantAlgebra (R := k) (Truncated k 4)))).obj (homOpGradedAction (koszulBimodule2 k) (leftUnderlying (koszulBimodule2 k))).toModule := by
  letI : IsIso ((toDerived (opposite (constantAlgebra (R := k) (Truncated k 4)))).map (rightActionUnit (koszulBimodule2 k))) :=
    (toDerived_map_isIso_iff _ _).2 (koszulRightActionUnit2_quasiIso k)
  exact asIso ((toDerived (opposite (constantAlgebra (R := k) (Truncated k 4)))).map (rightActionUnit (koszulBimodule2 k)))

/-- The actual derived Hom of the original A2 residue module is the regular Ext module,
via the full opposite-Ext-linear formality quasi-isomorphism. -/
def koszulHomResidueImage2 (k : Type) [Field k] :
    (koszulHomFunctor2 k).obj (Opposite.op ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))) ≅
      (toDerived (constantAlgebra (R := k) (Truncated k 4))).obj (regularModule (constantAlgebra (R := k) (Truncated k 4))) :=
  (koszulHomFunctor2 k).mapIso (koszulLeftResolutionDerivedIso2 k).op ≪≫
    (constantOppositeDerived (k := k) (E := Truncated k 4)).functor.mapIso
      (derivedHomOpOnProjective (koszulBimodule2 k) (leftUnderlying (koszulBimodule2 k)) (koszulLeft_isKProjective2 k)) ≪≫
        (constantOppositeDerived (k := k) (E := Truncated k 4)).functor.mapIso
          (koszulRightActionDerivedIso2 k).symm ≪≫
            constantOppositeRegularImage

end
end MaoLuKoszulGenerators
