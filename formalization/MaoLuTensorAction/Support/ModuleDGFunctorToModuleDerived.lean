import MaoLuTensorAction.Support.ModuleDGFunctorToModuleTriangulated
import MaoLuDGSupport.ModuleProjectiveDerivedFunctor
import MaoLuTensorAction.Support.ModuleInjectiveDerivedFunctor
import MaoLuTensorSupport.ModuleProjectiveSectionLinear
import MaoLuDGSupport.ModuleInjectiveSectionStructure
import MaoLuTensorSupport.ModuleProjectiveCounit
import MaoLuDGSupport.ModuleInjectiveUnit

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

def leftDerived : HomotopyDerived A ⥤ HomotopyDerived B :=
  projectiveLeftDerived A (F.toHomotopy ⋙ homotopyToDerived B)

def leftDerivedCounit : homotopyToDerived A ⋙ F.leftDerived ⟶ F.toHomotopy ⋙ homotopyToDerived B :=
  projectiveLeftDerivedCounit A (F.toHomotopy ⋙ homotopyToDerived B)

instance leftDerived_isLeftDerived : F.leftDerived.IsLeftDerivedFunctor F.leftDerivedCounit
    (homotopyQuasiIsomorphisms A) :=
  inferInstanceAs ((projectiveLeftDerived A (F.toHomotopy ⋙ homotopyToDerived B)).IsLeftDerivedFunctor
    (projectiveLeftDerivedCounit A (F.toHomotopy ⋙ homotopyToDerived B)) (homotopyQuasiIsomorphisms A))

def rightDerived : HomotopyDerived A ⥤ HomotopyDerived B :=
  injectiveRightDerived A (F.toHomotopy ⋙ homotopyToDerived B)

def rightDerivedUnit : F.toHomotopy ⋙ homotopyToDerived B ⟶ homotopyToDerived A ⋙ F.rightDerived :=
  injectiveRightDerivedUnit A (F.toHomotopy ⋙ homotopyToDerived B)

instance rightDerived_isRightDerived : F.rightDerived.IsRightDerivedFunctor F.rightDerivedUnit
    (homotopyQuasiIsomorphisms A) :=
  inferInstanceAs ((injectiveRightDerived A (F.toHomotopy ⋙ homotopyToDerived B)).IsRightDerivedFunctor
    (injectiveRightDerivedUnit A (F.toHomotopy ⋙ homotopyToDerived B)) (homotopyQuasiIsomorphisms A))

instance leftDerived_additive : F.leftDerived.Additive :=
  inferInstanceAs ((projectiveDerivedSection A ⋙ (F.toHomotopy ⋙ homotopyToDerived B)).Additive)

instance rightDerived_additive : F.rightDerived.Additive :=
  inferInstanceAs ((injectiveDerivedSection A ⋙ (F.toHomotopy ⋙ homotopyToDerived B)).Additive)

instance leftDerived_linear : F.leftDerived.Linear R :=
  inferInstanceAs ((projectiveDerivedSection A ⋙ (F.toHomotopy ⋙ homotopyToDerived B)).Linear R)

instance rightDerived_linear : F.rightDerived.Linear R :=
  inferInstanceAs ((injectiveDerivedSection A ⋙ (F.toHomotopy ⋙ homotopyToDerived B)).Linear R)

instance leftDerived_commShift : F.leftDerived.CommShift ℤ :=
  inferInstanceAs ((projectiveDerivedSection A ⋙ (F.toHomotopy ⋙ homotopyToDerived B)).CommShift ℤ)

instance rightDerived_commShift : F.rightDerived.CommShift ℤ :=
  inferInstanceAs ((injectiveDerivedSection A ⋙ (F.toHomotopy ⋙ homotopyToDerived B)).CommShift ℤ)

instance leftDerived_isTriangulated : F.leftDerived.IsTriangulated :=
  inferInstanceAs ((projectiveDerivedSection A ⋙ (F.toHomotopy ⋙ homotopyToDerived B)).IsTriangulated)

instance rightDerived_isTriangulated : F.rightDerived.IsTriangulated :=
  inferInstanceAs ((injectiveDerivedSection A ⋙ (F.toHomotopy ⋙ homotopyToDerived B)).IsTriangulated)

theorem leftDerivedCounit_app (M : ModuleHomotopyCategory A) :
    F.leftDerivedCounit.app M =
      (homotopyToDerived B).map (F.toHomotopy.map ((projectiveDerivedSectionAdjunction A).counit.app M)) := by
  change (((projectiveDerivedSectionAdjunction A).whiskerLeft (HomotopyDerived B)).counit.app
    (F.toHomotopy ⋙ homotopyToDerived B)).app M = _
  rw [Adjunction.whiskerLeft_counit_app_app]
  rfl

theorem rightDerivedUnit_app (M : ModuleHomotopyCategory A) :
    F.rightDerivedUnit.app M =
      (homotopyToDerived B).map (F.toHomotopy.map ((injectiveDerivedSectionAdjunction A).unit.app M)) := by
  change (((injectiveDerivedSectionAdjunction A).whiskerLeft (HomotopyDerived B)).unit.app
    (F.toHomotopy ⋙ homotopyToDerived B)).app M = _
  rw [Adjunction.whiskerLeft_unit_app_app]
  rfl

theorem leftDerivedCounit_isIso_of_projective (M : ModuleHomotopyCategory A) (hM : homotopyKProjective A M) :
    IsIso (F.leftDerivedCounit.app M) := by
  rw [F.leftDerivedCounit_app]
  letI := projectiveDerivedSectionCounit_isIso A M hM
  infer_instance

theorem rightDerivedUnit_isIso_of_injective (M : ModuleHomotopyCategory A) (hM : homotopyKInjective A M) :
    IsIso (F.rightDerivedUnit.app M) := by
  rw [F.rightDerivedUnit_app]
  letI := injectiveDerivedSectionUnit_isIso A M hM
  infer_instance

def leftDerivedProjectiveIso (M : LeftModule A) (hM : IsKProjective M) :
    F.leftDerived.obj ((strictToHomotopyDerived A).obj M) ≅
      (strictToHomotopyDerived B).obj (F.toFunctor.obj M) := by
  letI := F.leftDerivedCounit_isIso_of_projective ((toModuleHomotopy A).obj M) ((isKProjective_iff M).1 hM)
  exact asIso (F.leftDerivedCounit.app ((toModuleHomotopy A).obj M))

def rightDerivedInjectiveIso (M : LeftModule A) (hM : IsKInjective M) :
    (strictToHomotopyDerived B).obj (F.toFunctor.obj M) ≅
      F.rightDerived.obj ((strictToHomotopyDerived A).obj M) := by
  letI := F.rightDerivedUnit_isIso_of_injective ((toModuleHomotopy A).obj M) ((isKInjective_iff M).1 hM)
  exact asIso (F.rightDerivedUnit.app ((toModuleHomotopy A).obj M))

end DGAlgebra.ModuleDGFunctorToModule
