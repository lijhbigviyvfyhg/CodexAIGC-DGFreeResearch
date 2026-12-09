import MaoLuKoszulEvaluation.Support.ModuleEndHomDGFunctor
import MaoLuTensorAction.Support.BimoduleHomAction
import MaoLuKoszulEvaluation.Support.ModuleRestrictionDGFunctor
import MaoLuBimoduleBidual.Support.ModuleDGBimoduleLift
import MaoLuTensorAction.Support.ModuleDGFunctorToModuleDerived

/-! Actual Hom and derived Hom functors retaining an arbitrary additional right action. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleHomDGFunctor (P : Bimod A B) : ModuleDGFunctorToModule A B :=
  (moduleEndHomDGFunctor (InternalBimodule.toLeftModule P)).comp
    (restrictScalarsDGFunctor (bimoduleRightActionEndHom P))

abbrev bimoduleHomWithRightDGFunctor (P : Bimod A B) (C : Algebra R) :
    ModuleDGFunctorToModule (envelopingAlgebra A C) (envelopingAlgebra B C) :=
  (bimoduleHomDGFunctor P).bimoduleLift C

abbrev envelopingHomRightDerived (P : Bimod A B) (C : Algebra R) :
    HomotopyDerived (envelopingAlgebra A C) ⥤ HomotopyDerived (envelopingAlgebra B C) :=
  (bimoduleHomWithRightDGFunctor P C).rightDerived

abbrev envelopingHomRightDerivedUnit (P : Bimod A B) (C : Algebra R) :=
  (bimoduleHomWithRightDGFunctor P C).rightDerivedUnit

def envelopingHomRightDerivedInjectiveIso (P : Bimod A B) (C : Algebra R)
    (Q : LeftModule (envelopingAlgebra A C)) (hQ : IsKInjective Q) :
    (strictToHomotopyDerived _).obj ((bimoduleHomWithRightDGFunctor P C).toFunctor.obj Q) ≅
      (envelopingHomRightDerived P C).obj ((strictToHomotopyDerived _).obj Q) :=
  (bimoduleHomWithRightDGFunctor P C).rightDerivedInjectiveIso Q hQ

end DGAlgebra
