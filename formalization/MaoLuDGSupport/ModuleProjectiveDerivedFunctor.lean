import MaoLuDGSupport.ModuleProjectiveAdjunction
import MaoLuDGSupport.AdjunctionKanExtension
import DGAlgebra.ModuleDerivedHom
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-! Universal derived functors computed by the functorial K-projective model. -/

universe u v u₁ v₁
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
  {H : Type u₁} [Category.{v₁} H]

def projectiveRightDerived (F : (ModuleHomotopyCategory A)ᵒᵖ ⥤ H) : (HomotopyDerived A)ᵒᵖ ⥤ H :=
  (projectiveDerivedSection A).op ⋙ F

def projectiveRightDerivedUnit (F : (ModuleHomotopyCategory A)ᵒᵖ ⥤ H) :
    F ⟶ (homotopyToDerived A).op ⋙ projectiveRightDerived A F :=
  adjunctionLeftKanUnit (projectiveDerivedSectionAdjunction A).op F

instance projectiveRightDerived_isRightDerived (F : (ModuleHomotopyCategory A)ᵒᵖ ⥤ H) :
    (projectiveRightDerived A F).IsRightDerivedFunctor (projectiveRightDerivedUnit A F)
      (homotopyQuasiIsomorphisms A).op where
  isLeftKanExtension := adjunction_isLeftKanExtension (projectiveDerivedSectionAdjunction A).op F

def projectiveLeftDerived (F : ModuleHomotopyCategory A ⥤ H) : HomotopyDerived A ⥤ H :=
  projectiveDerivedSection A ⋙ F

def projectiveLeftDerivedCounit (F : ModuleHomotopyCategory A ⥤ H) :
    homotopyToDerived A ⋙ projectiveLeftDerived A F ⟶ F :=
  adjunctionRightKanCounit (projectiveDerivedSectionAdjunction A) F

instance projectiveLeftDerived_isLeftDerived (F : ModuleHomotopyCategory A ⥤ H) :
    (projectiveLeftDerived A F).IsLeftDerivedFunctor (projectiveLeftDerivedCounit A F)
      (homotopyQuasiIsomorphisms A) where
  isRightKanExtension := adjunction_isRightKanExtension (projectiveDerivedSectionAdjunction A) F

end DGAlgebra
