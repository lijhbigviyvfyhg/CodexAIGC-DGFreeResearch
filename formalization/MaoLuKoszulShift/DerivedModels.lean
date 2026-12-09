import MaoLuKoszulShift.ConeIso
import MaoLuKoszulShift.SourceShiftIso
import MaoLuKoszulFunctors.InjectiveHomModels
import DGAlgebra.ModuleProjectiveCoproduct

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The shifted K-projective source computes the actual derived functor. -/
def derivedHomShiftOnProjective (M : Bimod A B) (N : LeftModule A)
    (hN : IsKProjective N) (n : ℤ) :
    (derivedHomOpFunctor M).obj (Opposite.op ((toDerived A).obj (shiftModule N n))) ≅
      (toDerived (opposite B)).obj (shiftModule (homOpGradedAction M N).toModule (-n)) :=
  derivedHomOpOnProjective M (shiftModule N n) (isKProjective_shift A N hN n) ≪≫
    (toDerived (opposite B)).mapIso (homSourceShiftIso M N n)

/-- The actual cone of two K-projective modules is K-projective, so the
full opposite-module cone comparison computes the derived Hom image. -/
def derivedHomConeOnProjectives (M : Bimod A B) {N N' : LeftModule A}
    (f : N ⟶ N') (hN : IsKProjective N) (hN' : IsKProjective N') :
    (derivedHomOpFunctor M).obj (Opposite.op ((toDerived A).obj (moduleCone f))) ≅
      (toDerived (opposite B)).obj (shiftModule (moduleCone (homOpPrecomp M f)) (-1)) :=
  derivedHomOpOnProjective M (moduleCone f) (isKProjective_cone f hN hN') ≪≫
    (toDerived (opposite B)).mapIso (homConeIso M f)

/-- For an actual K-injective target the same shifted model works for every source. -/
def derivedHomShiftOnInjective (M : Bimod A B) (hM : IsKInjective (leftUnderlying M))
    (N : LeftModule A) (n : ℤ) :
    (derivedHomOpFunctor M).obj (Opposite.op ((toDerived A).obj (shiftModule N n))) ≅
      (toDerived (opposite B)).obj (shiftModule (homOpGradedAction M N).toModule (-n)) :=
  derivedHomOpOnInjective M hM (shiftModule N n) ≪≫
    (toDerived (opposite B)).mapIso (homSourceShiftIso M N n)

/-- K-injectivity of the target removes all source projectivity assumptions. -/
def derivedHomConeOnInjective (M : Bimod A B) (hM : IsKInjective (leftUnderlying M))
    {N N' : LeftModule A} (f : N ⟶ N') :
    (derivedHomOpFunctor M).obj (Opposite.op ((toDerived A).obj (moduleCone f))) ≅
      (toDerived (opposite B)).obj (shiftModule (moduleCone (homOpPrecomp M f)) (-1)) :=
  derivedHomOpOnInjective M hM (moduleCone f) ≪≫
    (toDerived (opposite B)).mapIso (homConeIso M f)

end
end MaoLuKoszulShift
