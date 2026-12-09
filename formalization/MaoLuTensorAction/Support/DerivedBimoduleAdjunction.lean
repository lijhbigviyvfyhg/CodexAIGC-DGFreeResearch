import MaoLuTensorAction.Support.BimoduleHomotopy
import MaoLuDGSupport.ModuleProjectiveDerivedFunctor
import MaoLuTensorAction.Support.ModuleInjectiveDerivedFunctor
import MaoLuTensorSupport.ModuleProjectiveSectionLinear
import MaoLuDGSupport.ModuleInjectiveSectionStructure

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def derivedBimoduleTensor (p : Bimod B A) : HomotopyDerived A ⥤ HomotopyDerived B :=
  projectiveLeftDerived A (bimoduleTensorHomotopy p ⋙ homotopyToDerived B)

def derivedBimoduleTensorCounit (p : Bimod B A) :
    homotopyToDerived A ⋙ derivedBimoduleTensor p ⟶ bimoduleTensorHomotopy p ⋙ homotopyToDerived B :=
  projectiveLeftDerivedCounit A (bimoduleTensorHomotopy p ⋙ homotopyToDerived B)

instance derivedBimoduleTensor_isLeftDerived (p : Bimod B A) :
    (derivedBimoduleTensor p).IsLeftDerivedFunctor (derivedBimoduleTensorCounit p)
      (homotopyQuasiIsomorphisms A) :=
  inferInstanceAs ((projectiveLeftDerived A (bimoduleTensorHomotopy p ⋙ homotopyToDerived B)).IsLeftDerivedFunctor
    (projectiveLeftDerivedCounit A (bimoduleTensorHomotopy p ⋙ homotopyToDerived B)) (homotopyQuasiIsomorphisms A))

def derivedBimoduleHom (p : Bimod B A) : HomotopyDerived B ⥤ HomotopyDerived A :=
  injectiveRightDerived B (bimoduleHomHomotopy p ⋙ homotopyToDerived A)

def derivedBimoduleHomUnit (p : Bimod B A) :
    bimoduleHomHomotopy p ⋙ homotopyToDerived A ⟶ homotopyToDerived B ⋙ derivedBimoduleHom p :=
  injectiveRightDerivedUnit B (bimoduleHomHomotopy p ⋙ homotopyToDerived A)

instance derivedBimoduleHom_isRightDerived (p : Bimod B A) :
    (derivedBimoduleHom p).IsRightDerivedFunctor (derivedBimoduleHomUnit p)
      (homotopyQuasiIsomorphisms B) :=
  inferInstanceAs ((injectiveRightDerived B (bimoduleHomHomotopy p ⋙ homotopyToDerived A)).IsRightDerivedFunctor
    (injectiveRightDerivedUnit B (bimoduleHomHomotopy p ⋙ homotopyToDerived A)) (homotopyQuasiIsomorphisms B))

def derivedBimoduleAdjunction (p : Bimod B A) : derivedBimoduleTensor p ⊣ derivedBimoduleHom p :=
  ((projectiveDerivedSectionAdjunction A).comp
    ((bimoduleTensorHomotopyAdjunction p).comp (injectiveDerivedSectionAdjunction B))).ofNatIsoRight
      (Functor.associator _ _ _)

instance derivedBimoduleHom_additive (p : Bimod B A) : (derivedBimoduleHom p).Additive :=
  inferInstanceAs ((injectiveDerivedSection B ⋙ (bimoduleHomHomotopy p ⋙ homotopyToDerived A)).Additive)

instance derivedBimoduleTensor_additive (p : Bimod B A) : (derivedBimoduleTensor p).Additive :=
  adjunction_left_additive (derivedBimoduleAdjunction p)

instance derivedBimoduleHom_linear (p : Bimod B A) : (derivedBimoduleHom p).Linear R :=
  inferInstanceAs ((injectiveDerivedSection B ⋙ (bimoduleHomHomotopy p ⋙ homotopyToDerived A)).Linear R)

instance derivedBimoduleTensor_linear (p : Bimod B A) : (derivedBimoduleTensor p).Linear R :=
  adjunction_left_linear R (derivedBimoduleAdjunction p)

def derivedBimoduleHomLinearEquiv (p : Bimod B A) (X : HomotopyDerived A) (Y : HomotopyDerived B) :
    ((derivedBimoduleTensor p).obj X ⟶ Y) ≃ₗ[R] (X ⟶ (derivedBimoduleHom p).obj Y) :=
  adjunctionHomLinearEquiv R (derivedBimoduleAdjunction p) X Y

instance derivedBimoduleTensor_isLeftAdjoint (p : Bimod B A) : (derivedBimoduleTensor p).IsLeftAdjoint :=
  (derivedBimoduleAdjunction p).isLeftAdjoint

instance derivedBimoduleHom_isRightAdjoint (p : Bimod B A) : (derivedBimoduleHom p).IsRightAdjoint :=
  (derivedBimoduleAdjunction p).isRightAdjoint

instance derivedBimoduleTensor_preservesColimits (p : Bimod B A) :
    Limits.PreservesColimitsOfSize.{u,u} (derivedBimoduleTensor p) := inferInstance

instance derivedBimoduleHom_preservesLimits (p : Bimod B A) :
    Limits.PreservesLimitsOfSize.{u,u} (derivedBimoduleHom p) := inferInstance

end DGAlgebra
