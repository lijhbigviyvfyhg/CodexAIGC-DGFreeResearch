import MaoLuDGSupport.RelativeTensorHomotopyFunctor
import MaoLuTensorSupport.AdjunctionProduct
import MaoLuDGSupport.ModuleProjectiveDerivedFunctor
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Functor.Currying

universe u v
open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def relativeTensorToDerived :
    (ModuleHomotopyCategory (oppositeAlgebra A) × ModuleHomotopyCategory A) ⥤
      DerivedCategory (ModuleCat R) :=
  Functor.uncurry.obj (relativeTensorHomotopyFunctor A) ⋙ DerivedCategory.Qh (C := ModuleCat R)

def derivedRelativeTensor : (HomotopyDerived (oppositeAlgebra A) × HomotopyDerived A) ⥤
    DerivedCategory (ModuleCat R) :=
  (projectiveDerivedSection (oppositeAlgebra A)).prod (projectiveDerivedSection A) ⋙
    relativeTensorToDerived A

def derivedRelativeTensorCounit :
    (homotopyToDerived (oppositeAlgebra A)).prod (homotopyToDerived A) ⋙
      derivedRelativeTensor A ⟶ relativeTensorToDerived A :=
  adjunctionRightKanCounit (productAdjunction
    (projectiveDerivedSectionAdjunction (oppositeAlgebra A))
    (projectiveDerivedSectionAdjunction A)) (relativeTensorToDerived A)

instance derivedRelativeTensor_isLeftDerivedFunctor :
    (derivedRelativeTensor A).IsLeftDerivedFunctor (derivedRelativeTensorCounit A)
      ((homotopyQuasiIsomorphisms (oppositeAlgebra A)).prod (homotopyQuasiIsomorphisms A)) where
  isRightKanExtension := adjunction_isRightKanExtension (productAdjunction
    (projectiveDerivedSectionAdjunction (oppositeAlgebra A))
    (projectiveDerivedSectionAdjunction A)) (relativeTensorToDerived A)

def LTensor : HomotopyDerived (oppositeAlgebra A) ⥤ HomotopyDerived A ⥤
    DerivedCategory (ModuleCat R) := Functor.curry.obj (derivedRelativeTensor A)

theorem derivedRelativeTensor_universal
    (G : (HomotopyDerived (oppositeAlgebra A) × HomotopyDerived A) ⥤ DerivedCategory (ModuleCat R))
    (β : (homotopyToDerived (oppositeAlgebra A)).prod (homotopyToDerived A) ⋙ G ⟶
      relativeTensorToDerived A) :
    ∃! τ : G ⟶ derivedRelativeTensor A,
      whiskerLeft ((homotopyToDerived (oppositeAlgebra A)).prod (homotopyToDerived A)) τ ≫
        derivedRelativeTensorCounit A = β := by
  let W := (homotopyQuasiIsomorphisms (oppositeAlgebra A)).prod (homotopyQuasiIsomorphisms A)
  refine ⟨(derivedRelativeTensor A).leftDerivedLift (derivedRelativeTensorCounit A) W G β,
    (derivedRelativeTensor A).leftDerived_fac (derivedRelativeTensorCounit A) W G β, ?_⟩
  intro τ hτ
  apply (derivedRelativeTensor A).leftDerived_ext (derivedRelativeTensorCounit A) W G
  rw [hτ, (derivedRelativeTensor A).leftDerived_fac]

end DGAlgebra
