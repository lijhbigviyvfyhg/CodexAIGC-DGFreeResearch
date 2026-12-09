import MaoLuDGSupport.ModuleInjectiveAdjunction
import MaoLuDGSupport.AdjunctionKanExtension
import Mathlib.CategoryTheory.Functor.Derived.RightDerived

universe u u₁ v₁
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R) {H : Type u₁} [Category.{v₁} H]

def injectiveRightDerived (F : ModuleHomotopyCategory A ⥤ H) : HomotopyDerived A ⥤ H :=
  injectiveDerivedSection A ⋙ F

def injectiveRightDerivedUnit (F : ModuleHomotopyCategory A ⥤ H) :
    F ⟶ homotopyToDerived A ⋙ injectiveRightDerived A F :=
  adjunctionLeftKanUnit (injectiveDerivedSectionAdjunction A) F

instance injectiveRightDerived_isRightDerived (F : ModuleHomotopyCategory A ⥤ H) :
    (injectiveRightDerived A F).IsRightDerivedFunctor (injectiveRightDerivedUnit A F)
      (homotopyQuasiIsomorphisms A) where
  isLeftKanExtension := adjunction_isLeftKanExtension (injectiveDerivedSectionAdjunction A) F

end DGAlgebra
