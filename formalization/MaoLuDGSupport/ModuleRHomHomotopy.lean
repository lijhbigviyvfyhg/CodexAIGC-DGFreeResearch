import MaoLuDGSupport.ModuleProjectiveDerivedFunctor
import DGAlgebra.ModuleRHomProjective

/-! Derived Hom on the homotopy localization, using functorial projective replacement. -/

universe u v
open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def moduleHomToDerivedFunctor :
    (ModuleHomotopyCategory A)ᵒᵖ ⥤ ModuleHomotopyCategory A ⥤ DerivedCategory (ModuleCat R) :=
  moduleHomHomotopyFunctor A ⋙
    (Functor.whiskeringRight (ModuleHomotopyCategory A)
      (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ))
      (DerivedCategory (ModuleCat R))).obj DerivedCategory.Qh

def projectiveRHomFirst :
    (HomotopyDerived A)ᵒᵖ ⥤ ModuleHomotopyCategory A ⥤ DerivedCategory (ModuleCat R) :=
  projectiveRightDerived A (moduleHomToDerivedFunctor A)

theorem projectiveRHomFirst_inverts (X : (HomotopyDerived A)ᵒᵖ) :
    (homotopyQuasiIsomorphisms A).IsInvertedBy ((projectiveRHomFirst A).obj X) := by
  rintro ⟨M⟩ ⟨N⟩ f hf
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
  let p : LeftModule A := ((projectiveDerivedSection A).obj X.unop).as
  have hp : IsKProjective p :=
    (isKProjective_iff p).2 (projectiveDerivedSection_projective A X.unop)
  have hf' : IsQuasiIso f := (toModuleHomotopy_mem_quasiIso_iff A f).1 hf
  haveI := moduleHomPostcomp_quasiIso p hp f hf'
  change IsIso (DerivedCategory.Qh.map
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      (moduleHomPostcomp p f)))
  apply (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso (ModuleCat R))
    (moduleHomPostcomp p f)).1
  change IsIso (DerivedCategory.Q.map (moduleHomPostcomp p f))
  infer_instance

def projectiveRHomFirstInverting :
    (HomotopyDerived A)ᵒᵖ ⥤ (homotopyQuasiIsomorphisms A).FunctorsInverting
      (DerivedCategory (ModuleCat R)) :=
  ObjectProperty.lift _ (projectiveRHomFirst A) (projectiveRHomFirst_inverts A)

def RHomBook :
    (HomotopyDerived A)ᵒᵖ ⥤ HomotopyDerived A ⥤ DerivedCategory (ModuleCat R) :=
  projectiveRHomFirstInverting A ⋙
    (Localization.functorEquivalence (homotopyToDerived A) (homotopyQuasiIsomorphisms A)
      (DerivedCategory (ModuleCat R))).inverse

def RHomBookFactors :
    RHomBook A ⋙
        (Functor.whiskeringLeft (ModuleHomotopyCategory A) (HomotopyDerived A)
          (DerivedCategory (ModuleCat R))).obj (homotopyToDerived A) ≅
      projectiveRHomFirst A :=
  localizationFamilyFactors (homotopyToDerived A) (homotopyQuasiIsomorphisms A)
    (projectiveRHomFirstInverting A)

def RHomBookUnit :
    moduleHomToDerivedFunctor A ⟶ (homotopyToDerived A).op ⋙
      (RHomBook A ⋙ (Functor.whiskeringLeft (ModuleHomotopyCategory A) (HomotopyDerived A)
        (DerivedCategory (ModuleCat R))).obj (homotopyToDerived A)) :=
  projectiveRightDerivedUnit A (moduleHomToDerivedFunctor A) ≫
    whiskerLeft (homotopyToDerived A).op (RHomBookFactors A).inv

end DGAlgebra
