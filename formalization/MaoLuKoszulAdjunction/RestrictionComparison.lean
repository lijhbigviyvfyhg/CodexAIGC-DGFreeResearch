import MaoLuKoszulAdjunction.DerivedAdjunction
import MaoLuKoszulBidual.ReverseImages
import MaoLuScalarSupport.ModuleRestrictionHomotopy

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

def homotopyStrictRestrictionPreIso (f : A ⟶ B) :
    toModuleHomotopy B ⋙ (restrictScalarsHomotopy f ⋙ homotopyToStrictDerived A) ≅
      restrictScalars f ⋙ toDerived A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictScalarsHomotopyFactors f) (homotopyToStrictDerived A) ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (restrictScalars f) (derivedEquivalenceInverseFactors A)

def quasiIsoRestrictionHomotopyPreIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    toModuleHomotopy B ⋙
      (homotopyToStrictDerived B ⋙ (MaoLuScalar.quasiIsoStrictDerivedEquivalence f hf).functor) ≅
        restrictScalars f ⋙ toDerived A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedEquivalenceInverseFactors B)
      (MaoLuScalar.quasiIsoStrictDerivedEquivalence f hf).functor ≪≫
        quasiIsoStrictDerivedFactors f hf

def homotopyStrictRestrictionIso (f : A ⟶ B) (hf : QuasiIso f.hom) :
    restrictScalarsHomotopy f ⋙ homotopyToStrictDerived A ≅
      homotopyToStrictDerived B ⋙ (MaoLuScalar.quasiIsoStrictDerivedEquivalence f hf).functor :=
  CategoryTheory.Quotient.natIsoLift (moduleHomotopyRelation B)
    (homotopyStrictRestrictionPreIso f ≪≫ (quasiIsoRestrictionHomotopyPreIso f hf).symm)

/-- The reverse functor in the derived adjunction is naturally isomorphic
to the already constructed reverse enhanced derived Hom functor. -/
def derivedReverseHomComparison (M : Bimod A B) :
    derivedReverseHomFunctor M ≅ reverseHomOpFunctor M :=
  Functor.isoWhiskerLeft
    ((projectiveDerivedEmbedding (opposite B)).op ⋙ homOpHomotopyFunctor (oppositeBimodule M))
    (homotopyStrictRestrictionIso (oppositeInvolution A).inv (by infer_instance))

def existingDerivedHomAdjunction (M : Bimod A B) :
    (derivedHomOpFunctor M).rightOp ⊣ reverseHomOpFunctor M :=
  (derivedHomAdjunction M).ofNatIsoRight (derivedReverseHomComparison M)

end
end MaoLuKoszulAdjunction
