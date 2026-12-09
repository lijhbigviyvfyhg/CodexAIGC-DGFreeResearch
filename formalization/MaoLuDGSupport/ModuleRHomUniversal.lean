import MaoLuDGSupport.ModuleRHomHomotopy
import MaoLuDGSupport.BifunctorKanExtension

/-! The simultaneous universal property of the derived Hom bifunctor. -/

universe u v
open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

instance homotopyDerivedHomRestriction_full :
    ((Functor.whiskeringLeft (ModuleHomotopyCategory A) (HomotopyDerived A)
      (DerivedCategory (ModuleCat R))).obj (homotopyToDerived A)).Full :=
  Localization.full_whiskeringLeft (homotopyToDerived A) (homotopyQuasiIsomorphisms A) _

instance homotopyDerivedHomRestriction_faithful :
    ((Functor.whiskeringLeft (ModuleHomotopyCategory A) (HomotopyDerived A)
      (DerivedCategory (ModuleCat R))).obj (homotopyToDerived A)).Faithful :=
  Localization.faithful_whiskeringLeft (homotopyToDerived A) (homotopyQuasiIsomorphisms A) _

instance RHomBookRestriction_isLeftKanExtension :
    (RHomBook A ⋙ (Functor.whiskeringLeft (ModuleHomotopyCategory A) (HomotopyDerived A)
      (DerivedCategory (ModuleCat R))).obj (homotopyToDerived A)).IsLeftKanExtension
        (RHomBookUnit A) := by
  letI : (projectiveRHomFirst A).IsLeftKanExtension
      (projectiveRightDerivedUnit A (moduleHomToDerivedFunctor A)) :=
    adjunction_isLeftKanExtension (projectiveDerivedSectionAdjunction A).op _
  exact Functor.isLeftKanExtension_of_iso (RHomBookFactors A).symm
    (projectiveRightDerivedUnit A (moduleHomToDerivedFunctor A)) (RHomBookUnit A) rfl

def RHomBookHomEquiv
    (G : (HomotopyDerived A)ᵒᵖ ⥤ HomotopyDerived A ⥤ DerivedCategory (ModuleCat R)) :
    (RHomBook A ⟶ G) ≃
      (moduleHomToDerivedFunctor A ⟶ bifunctorRestriction
        (homotopyToDerived A).op (homotopyToDerived A) G) :=
  bifunctorKanHomEquiv (homotopyToDerived A).op (homotopyToDerived A)
    (moduleHomToDerivedFunctor A) (RHomBook A) (RHomBookUnit A) G

theorem RHomBook_universal
    (G : (HomotopyDerived A)ᵒᵖ ⥤ HomotopyDerived A ⥤ DerivedCategory (ModuleCat R))
    (β : moduleHomToDerivedFunctor A ⟶ bifunctorRestriction
      (homotopyToDerived A).op (homotopyToDerived A) G) :
    ∃! τ : RHomBook A ⟶ G,
      RHomBookUnit A ≫ whiskerLeft (homotopyToDerived A).op
        (whiskerRight τ ((Functor.whiskeringLeft (ModuleHomotopyCategory A) (HomotopyDerived A)
          (DerivedCategory (ModuleCat R))).obj (homotopyToDerived A))) = β :=
  bifunctorKan_universal (homotopyToDerived A).op (homotopyToDerived A)
    (moduleHomToDerivedFunctor A) (RHomBook A) (RHomBookUnit A) G β

end DGAlgebra
