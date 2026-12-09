import MaoLuKoszulFunctors.HomotopyFunctor
import DGAlgebra.ModuleRHomExists

namespace MaoLuKoszulFunctors
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def homotopyToStrictDerived (A : DGAlgebra.Algebra R) :
    ModuleHomotopyCategory A ⥤ Derived A :=
  homotopyToDerived A ⋙ (derivedEquivalence A).inverse

def kProjectiveHomOpFunctor (M : Bimod A B) :
    (KProjectiveCategory A)ᵒᵖ ⥤ Derived (opposite B) :=
  (homotopyKProjective A).ι.op ⋙ homOpHomotopyFunctor M ⋙
    homotopyToStrictDerived (opposite B)

/-- Derived Hom in the source variable, retaining the entire opposite B action.
The source is replaced by a genuine K-projective DG module. -/
def derivedHomOpFunctor (M : Bimod A B) :
    (Derived A)ᵒᵖ ⥤ Derived (opposite B) :=
  (kProjectiveStrictDerivedEquivalenceAll A).inverse.op ⋙ kProjectiveHomOpFunctor M

def derivedHomOpFunctorFactors (M : Bimod A B) :
    (kProjectiveStrictDerivedEquivalenceAll A).functor.op ⋙ derivedHomOpFunctor M ≅
      kProjectiveHomOpFunctor M :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (kProjectiveStrictDerivedEquivalenceAll A).op.unitIso.symm
      (kProjectiveHomOpFunctor M) ≪≫ Functor.leftUnitor _

end
end MaoLuKoszulFunctors
