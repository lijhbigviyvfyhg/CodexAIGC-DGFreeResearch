import MaoLuKoszulFunctors.DerivedFunctor
import MaoLuKoszulFunctors.RegularHomEvaluation
import DGAlgebra.ModuleFreeProjective

namespace MaoLuKoszulFunctors
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def kProjectiveModel (P : LeftModule A) (hP : IsKProjective P) : KProjectiveCategory A :=
  ⟨(toModuleHomotopy A).obj P,(isKProjective_iff P).1 hP⟩

def kProjectiveModelImageIso (P : LeftModule A) (hP : IsKProjective P) :
    (kProjectiveStrictDerivedEquivalenceAll A).functor.obj (kProjectiveModel P hP) ≅
      (toDerived A).obj P :=
  (derivedEquivalenceInverseFactors A).app P

/-- An explicit K-projective source computes the enhanced derived Hom as an
actual DG module over the entire opposite algebra. -/
def derivedHomOpOnProjective (M : Bimod A B) (P : LeftModule A) (hP : IsKProjective P) :
    (derivedHomOpFunctor M).obj (Opposite.op ((toDerived A).obj P)) ≅
      (toDerived (opposite B)).obj (homOpGradedAction M P).toModule :=
  (derivedHomOpFunctor M).mapIso (kProjectiveModelImageIso P hP).op ≪≫
    (derivedHomOpFunctorFactors M).app (Opposite.op (kProjectiveModel P hP)) ≪≫
      (derivedEquivalenceInverseFactors (opposite B)).app (homOpGradedAction M P).toModule

/-- The image of the actual regular A module is the original Koszul bimodule
with its full opposite B action, via evaluation at the algebra unit. -/
def derivedHomOpOnRegular (M : Bimod A B) :
    (derivedHomOpFunctor M).obj (Opposite.op ((toDerived A).obj (regularModule A))) ≅
      (toDerived (opposite B)).obj (rightAsLeft M) :=
  derivedHomOpOnProjective M (regularModule A) (isKProjective_regularModule A) ≪≫
    (toDerived (opposite B)).mapIso (homOpRegularEvaluationIso M)

end
end MaoLuKoszulFunctors
