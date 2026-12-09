import MaoLuTensorAction.Support.DerivedBimoduleAdjunction
import MaoLuTensorSupport.ModuleProjectiveCounit
import MaoLuDGSupport.ModuleInjectiveUnit

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem derivedBimoduleTensorCounit_app (p : Bimod B A) (M : ModuleHomotopyCategory A) :
    (derivedBimoduleTensorCounit p).app M =
      (homotopyToDerived B).map ((bimoduleTensorHomotopy p).map
        ((projectiveDerivedSectionAdjunction A).counit.app M)) := by
  change (((projectiveDerivedSectionAdjunction A).whiskerLeft (HomotopyDerived B)).counit.app
    (bimoduleTensorHomotopy p ⋙ homotopyToDerived B)).app M = _
  rw [Adjunction.whiskerLeft_counit_app_app]
  rfl

theorem derivedBimoduleTensorCounit_isIso_of_projective (p : Bimod B A) (M : ModuleHomotopyCategory A)
    (hM : homotopyKProjective A M) : IsIso ((derivedBimoduleTensorCounit p).app M) := by
  rw [derivedBimoduleTensorCounit_app]
  letI := projectiveDerivedSectionCounit_isIso A M hM
  infer_instance

def derivedBimoduleTensorProjectiveIso (p : Bimod B A) (M : LeftModule A) (hM : IsKProjective M) :
    (derivedBimoduleTensor p).obj ((strictToHomotopyDerived A).obj M) ≅
      (strictToHomotopyDerived B).obj ((bimoduleTensorModuleFunctor p).obj M) := by
  letI := derivedBimoduleTensorCounit_isIso_of_projective p ((toModuleHomotopy A).obj M)
    ((isKProjective_iff M).1 hM)
  exact asIso ((derivedBimoduleTensorCounit p).app ((toModuleHomotopy A).obj M))

theorem derivedBimoduleHomUnit_app (p : Bimod B A) (N : ModuleHomotopyCategory B) :
    (derivedBimoduleHomUnit p).app N =
      (homotopyToDerived A).map ((bimoduleHomHomotopy p).map
        ((injectiveDerivedSectionAdjunction B).unit.app N)) := by
  change (((injectiveDerivedSectionAdjunction B).whiskerLeft (HomotopyDerived A)).unit.app
    (bimoduleHomHomotopy p ⋙ homotopyToDerived A)).app N = _
  rw [Adjunction.whiskerLeft_unit_app_app]
  rfl

theorem derivedBimoduleHomUnit_isIso_of_injective (p : Bimod B A) (N : ModuleHomotopyCategory B)
    (hN : homotopyKInjective B N) : IsIso ((derivedBimoduleHomUnit p).app N) := by
  rw [derivedBimoduleHomUnit_app]
  letI := injectiveDerivedSectionUnit_isIso B N hN
  infer_instance

def derivedBimoduleHomInjectiveIso (p : Bimod B A) (N : LeftModule B) (hN : IsKInjective N) :
    (strictToHomotopyDerived A).obj ((bimoduleHomModuleFunctor p).obj N) ≅
      (derivedBimoduleHom p).obj ((strictToHomotopyDerived B).obj N) := by
  letI := derivedBimoduleHomUnit_isIso_of_injective p ((toModuleHomotopy B).obj N)
    ((isKInjective_iff N).1 hN)
  exact asIso ((derivedBimoduleHomUnit p).app ((toModuleHomotopy B).obj N))

def KProjectiveResolution.derivedBimoduleTensorIso (p : Bimod B A) {M : LeftModule A}
    (ρ : KProjectiveResolution M) :
    (derivedBimoduleTensor p).obj ((strictToHomotopyDerived A).obj M) ≅
      (strictToHomotopyDerived B).obj ((bimoduleTensorModuleFunctor p).obj ρ.source) :=
  (derivedBimoduleTensor p).mapIso (ρ.derivedIso A).symm ≪≫
    derivedBimoduleTensorProjectiveIso p ρ.source ρ.projective

def KInjectiveResolution.derivedBimoduleHomIso (p : Bimod B A) {N : LeftModule B}
    (ρ : KInjectiveResolution N) :
    (derivedBimoduleHom p).obj ((strictToHomotopyDerived B).obj N) ≅
      (strictToHomotopyDerived A).obj ((bimoduleHomModuleFunctor p).obj ρ.target) :=
  (derivedBimoduleHom p).mapIso (ρ.derivedIso B) ≪≫
    (derivedBimoduleHomInjectiveIso p ρ.target ρ.injective).symm

end DGAlgebra
