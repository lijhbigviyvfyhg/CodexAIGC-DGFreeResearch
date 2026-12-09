import MaoLuDGSupport.ModuleRHomUniversal
import MaoLuDGSupport.BifunctorKanUncurry
import Mathlib.CategoryTheory.Localization.Prod

/-! RHom has the full joint right derived universal property in mathlib's interface. -/

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def RHomBookUncurry :
    (HomotopyDerived A)ᵒᵖ × HomotopyDerived A ⥤ DerivedCategory (ModuleCat R) :=
  Functor.uncurry.obj (RHomBook A)

def RHomBookUncurryUnit :
    Functor.uncurry.obj (moduleHomToDerivedFunctor A) ⟶
      (homotopyToDerived A).op.prod (homotopyToDerived A) ⋙ RHomBookUncurry A :=
  bifunctorUncurryUnit (homotopyToDerived A).op (homotopyToDerived A)
    (moduleHomToDerivedFunctor A) (RHomBook A) (RHomBookUnit A)

instance RHomBook_isRightDerivedFunctor :
    (RHomBookUncurry A).IsRightDerivedFunctor (RHomBookUncurryUnit A)
      ((homotopyQuasiIsomorphisms A).op.prod (homotopyQuasiIsomorphisms A)) where
  isLeftKanExtension :=
    bifunctorUncurry_isLeftKanExtension (homotopyToDerived A).op (homotopyToDerived A)
      (moduleHomToDerivedFunctor A) (RHomBook A) (RHomBookUnit A)

end DGAlgebra
