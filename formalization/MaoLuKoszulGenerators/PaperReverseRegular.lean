import MaoLuKoszulGenerators.ReverseRegular
import MaoLuKoszulGenerators.RegularRestriction
import MaoLuKoszulBidual.PaperRoundTripObjects
import MaoLuExt.KProjective

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulBimodules MaoLuKoszulDual
open MaoLuDG MaoLuResolution MaoLuExt
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]

def constantOppositeInverseRegular :
    (constantOppositeDerived (k := k) (E := E)).inverse.obj
        ((toDerived (constantAlgebra (R := k) E)).obj (regularModule (constantAlgebra (R := k) E))) ≅
      (toDerived (opposite (constantAlgebra (R := k) E))).obj
        (regularModule (opposite (constantAlgebra (R := k) E))) :=
  constantOppositeInverseImage (regularModule (constantAlgebra (R := k) E)) ≪≫
    (toDerived (opposite (constantAlgebra (R := k) E))).mapIso
      (regularRestrictionIso (MaoLuRightActions.constantOppositeIso (R := k) (S := E))).symm

def resolutionDerivedIso1 (k : Type) [CommRing k] :
    (toDerived (dgAlgebra (data1 k))).obj (vectorModule (semiFree1 k)) ≅
      (toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)) := by
  letI : IsIso ((toDerived (dgAlgebra (data1 k))).map (dgAugmentation1 k)) :=
    (toDerived_map_isIso_iff _ _).2 (dgAugmentation1_quasiIso k)
  exact asIso ((toDerived (dgAlgebra (data1 k))).map (dgAugmentation1 k))

def resolutionDerivedIso2 (k : Type) [CommRing k] :
    (toDerived (dgAlgebra (data2 k))).obj (vectorModule (semiFree2 k)) ≅
      (toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)) := by
  letI : IsIso ((toDerived (dgAlgebra (data2 k))).map (dgAugmentation2 k)) :=
    (toDerived_map_isIso_iff _ _).2 (dgAugmentation2_quasiIso k)
  exact asIso ((toDerived (dgAlgebra (data2 k))).map (dgAugmentation2 k))

/-- The actual reverse Hom of the regular Ext algebra is the original A₁ residue module.
The final augmentation is a map of A₁-modules. -/
def koszulReverseRegularImage1 (k : Type) [Field k] :
    (koszulReverseHomFunctor1 k).obj
        (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
          (regularModule (constantAlgebra (R := k) (Truncated k 3))))) ≅
      (toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)) :=
  (reverseHomOpFunctor (koszulBimodule1 k)).mapIso (constantOppositeInverseRegular (k := k) (E := Truncated k 3)).symm.op ≪≫
    reverseHomOpOnRegular (koszulBimodule1 k) ≪≫
      (toDerived (dgAlgebra (data1 k))).mapIso
        (resolutionBimodule_leftIso (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) ≪≫
          resolutionDerivedIso1 k

/-- The corresponding full A₂-linear regular-to-residue comparison. -/
def koszulReverseRegularImage2 (k : Type) [Field k] :
    (koszulReverseHomFunctor2 k).obj
        (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
          (regularModule (constantAlgebra (R := k) (Truncated k 4))))) ≅
      (toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)) :=
  (reverseHomOpFunctor (koszulBimodule2 k)).mapIso (constantOppositeInverseRegular (k := k) (E := Truncated k 4)).symm.op ≪≫
    reverseHomOpOnRegular (koszulBimodule2 k) ≪≫
      (toDerived (dgAlgebra (data2 k))).mapIso
        (resolutionBimodule_leftIso (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) ≪≫
          resolutionDerivedIso2 k

end
end MaoLuKoszulGenerators
