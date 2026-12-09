import MaoLuKoszulBidual.ReverseImages

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuDoubleCentralizer
open MaoLuDG MaoLuResolution MaoLuExt MaoLuInvariants MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]

def constantOppositeInverseImage (P : LeftModule (constantAlgebra (R := k) E)) :
    (constantOppositeDerived (k := k) (E := E)).inverse.obj
        ((toDerived (constantAlgebra (R := k) E)).obj P) ≅
      (toDerived (opposite (constantAlgebra (R := k) E))).obj
        ((restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).hom).obj P) :=
  (constantOppositeDerived (k := k) (E := E)).inverse.mapIso
    (constantOppositeRestrictedImage P).symm ≪≫
      ((constantOppositeDerived (k := k) (E := E)).unitIso.app _).symm

def koszulReverseResidueImage1 (k : Type) [Field k] :
    (koszulReverseHomFunctor1 k).obj
      (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
        (residueDGModule constant3))) ≅
      (toDerived (dgAlgebra (data1 k))).obj (regularModule (dgAlgebra (data1 k))) :=
  (reverseHomOpFunctor (koszulBimodule1 k)).mapIso
    (constantOppositeInverseImage (residueDGModule (constant3 (k := k)))).symm.op ≪≫
      koszulReverseOpResidueImage1 k

def koszulReverseResidueImage2 (k : Type) [Field k] :
    (koszulReverseHomFunctor2 k).obj
      (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
        (residueDGModule constant4))) ≅
      (toDerived (dgAlgebra (data2 k))).obj (regularModule (dgAlgebra (data2 k))) :=
  (reverseHomOpFunctor (koszulBimodule2 k)).mapIso
    (constantOppositeInverseImage (residueDGModule (constant4 (k := k)))).symm.op ≪≫
      koszulReverseOpResidueImage2 k

/-- Object comparisons on the two actual generators. Naturality on their
generated subcategories is a further obligation. -/
def regularDoubleHomObjectIso1 (k : Type) [Field k] :
    (koszulReverseHomFunctor1 k).obj
      (Opposite.op ((koszulHomFunctor1 k).obj
        (Opposite.op ((toDerived (dgAlgebra (data1 k))).obj (regularModule (dgAlgebra (data1 k))))))) ≅
      (toDerived (dgAlgebra (data1 k))).obj (regularModule (dgAlgebra (data1 k))) :=
  (koszulReverseHomFunctor1 k).mapIso (koszulHomRegularImage1 k).symm.op ≪≫
    koszulReverseResidueImage1 k

def regularDoubleHomObjectIso2 (k : Type) [Field k] :
    (koszulReverseHomFunctor2 k).obj
      (Opposite.op ((koszulHomFunctor2 k).obj
        (Opposite.op ((toDerived (dgAlgebra (data2 k))).obj (regularModule (dgAlgebra (data2 k))))))) ≅
      (toDerived (dgAlgebra (data2 k))).obj (regularModule (dgAlgebra (data2 k))) :=
  (koszulReverseHomFunctor2 k).mapIso (koszulHomRegularImage2 k).symm.op ≪≫
    koszulReverseResidueImage2 k

def residueDoubleHomObjectIso1 (k : Type) [Field k] :
    (koszulHomFunctor1 k).obj
      (Opposite.op ((koszulReverseHomFunctor1 k).obj
        (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj
          (residueDGModule constant3))))) ≅
      (toDerived (constantAlgebra (R := k) (Truncated k 3))).obj (residueDGModule constant3) :=
  (koszulHomFunctor1 k).mapIso (koszulReverseResidueImage1 k).symm.op ≪≫
    koszulHomRegularImage1 k

def residueDoubleHomObjectIso2 (k : Type) [Field k] :
    (koszulHomFunctor2 k).obj
      (Opposite.op ((koszulReverseHomFunctor2 k).obj
        (Opposite.op ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj
          (residueDGModule constant4))))) ≅
      (toDerived (constantAlgebra (R := k) (Truncated k 4))).obj (residueDGModule constant4) :=
  (koszulHomFunctor2 k).mapIso (koszulReverseResidueImage2 k).symm.op ≪≫
    koszulHomRegularImage2 k

end
end MaoLuKoszulBidual
