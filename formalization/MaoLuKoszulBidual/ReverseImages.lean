import MaoLuKoszulBidual.ResidueSocleIsomorphisms

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuDoubleCentralizer
open MaoLuDG MaoLuResolution MaoLuExt MaoLuInvariants MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
variable {k : Type} [CommRing k] {A B : DGAlgebra.Algebra k}

def reverseHomOpFunctor (M : Bimod A B) : (Derived (opposite B))ᵒᵖ ⥤ Derived A :=
  derivedHomOpFunctor (oppositeBimodule M) ⋙ (doubleOppositeDerived A).functor

def reverseHomOpOnInjective (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M))) (P : LeftModule (opposite B)) :
    (reverseHomOpFunctor M).obj (Opposite.op ((toDerived (opposite B)).obj P)) ≅
      (toDerived A).obj
        ((restrictScalars (oppositeInvolution A).inv).obj
          (homOpGradedAction (oppositeBimodule M) P).toModule) :=
  (doubleOppositeDerived A).functor.mapIso
    (derivedHomOpOnInjective (oppositeBimodule M) hM P) ≪≫
      (quasiIsoStrictDerivedFactors (oppositeInvolution A).inv (by infer_instance)).app _

def koszulReverseOpResidueImage1 (k : Type) [Field k] :
    (reverseHomOpFunctor (koszulBimodule1 k)).obj
      (Opposite.op ((toDerived (opposite (constantAlgebra (R := k) (Truncated k 3)))).obj
        (oppositeResidueModule constant3))) ≅
      (toDerived (dgAlgebra (data1 k))).obj (regularModule (dgAlgebra (data1 k))) :=
  reverseHomOpOnInjective (koszulBimodule1 k) (koszulOppositeTarget1_isKInjective k) _ ≪≫
    (toDerived (dgAlgebra (data1 k))).mapIso (residueSocleModuleIso1 k).symm

def koszulReverseOpResidueImage2 (k : Type) [Field k] :
    (reverseHomOpFunctor (koszulBimodule2 k)).obj
      (Opposite.op ((toDerived (opposite (constantAlgebra (R := k) (Truncated k 4)))).obj
        (oppositeResidueModule constant4))) ≅
      (toDerived (dgAlgebra (data2 k))).obj (regularModule (dgAlgebra (data2 k))) :=
  reverseHomOpOnInjective (koszulBimodule2 k) (koszulOppositeTarget2_isKInjective k) _ ≪≫
    (toDerived (dgAlgebra (data2 k))).mapIso (residueSocleModuleIso2 k).symm

end
end MaoLuKoszulBidual
