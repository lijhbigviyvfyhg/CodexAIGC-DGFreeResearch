import MaoLuDGSupport.ModuleHomotopyProducts
import MaoLuDGSupport.ModuleInjectiveSectionStructure
import MaoLuDGSupport.ModuleProjectiveSectionTriangulated
import MaoLuDGSupport.BaseDerivedEquivalence
import Mathlib.CategoryTheory.Adjunction.Limits

universe u v
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R) {S : Type u}

instance homotopyToDerived_isLeftAdjoint : (homotopyToDerived A).IsLeftAdjoint :=
  (injectiveDerivedSectionAdjunction A).isLeftAdjoint

instance homotopyToDerived_isRightAdjoint : (homotopyToDerived A).IsRightAdjoint :=
  (projectiveDerivedSectionAdjunction A).isRightAdjoint

instance homotopyDerived_hasCoproduct (X : S → HomotopyDerived A) : HasCoproduct X := by
  let T := injectiveDerivedSection A
  let Q := homotopyToDerived A
  letI : HasColimit (Discrete.functor (fun s => T.obj (X s)) ⋙ Q) := inferInstance
  let e : (Discrete.functor (fun s => T.obj (X s)) ⋙ Q) ≅ Discrete.functor X :=
    Discrete.natIso (fun s => (injectiveDerivedSectionCounitIso A).app (X s.as))
  exact hasColimit_of_iso e.symm

instance homotopyDerived_hasProduct (X : S → HomotopyDerived A) : HasProduct X := by
  let T := injectiveDerivedSection A
  let Q := homotopyToDerived A
  letI : HasLimit (Discrete.functor (fun s => T.obj (X s)) ⋙ Q) := inferInstance
  let e : (Discrete.functor (fun s => T.obj (X s)) ⋙ Q) ≅ Discrete.functor X :=
    Discrete.natIso (fun s => (injectiveDerivedSectionCounitIso A).app (X s.as))
  exact hasLimit_of_iso e

instance homotopyDerived_hasCoproducts : HasCoproducts.{u} (HomotopyDerived A) :=
  fun S => {
    has_colimit := fun F => by
      letI : HasCoproduct (fun s : S => F.obj ⟨s⟩) := homotopyDerived_hasCoproduct A _
      exact hasColimit_of_iso (Discrete.natIsoFunctor (F := F)) }

instance homotopyDerived_hasProducts : HasProducts.{u} (HomotopyDerived A) :=
  fun S => {
    has_limit := fun F => by
      letI : HasProduct (fun s : S => F.obj ⟨s⟩) := homotopyDerived_hasProduct A _
      exact hasLimit_of_iso (Discrete.natIsoFunctor (F := F)).symm }

instance derived_hasCoproducts : HasCoproducts.{u} (Derived A) :=
  fun _ => Adjunction.hasColimitsOfShape_of_equivalence (derivedEquivalence A).functor

instance derived_hasProducts : HasProducts.{u} (Derived A) :=
  fun _ => Adjunction.hasLimitsOfShape_of_equivalence (derivedEquivalence A).functor

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

instance nativeDerived_hasCoproducts : HasCoproducts.{u} (DerivedCategory (ModuleCat R)) :=
  fun _ => Adjunction.hasColimitsOfShape_of_equivalence (baseDerivedEquivalence (R := R)).inverse

instance nativeDerived_hasProducts : HasProducts.{u} (DerivedCategory (ModuleCat R)) :=
  fun _ => Adjunction.hasLimitsOfShape_of_equivalence (baseDerivedEquivalence (R := R)).inverse

end DGAlgebra
