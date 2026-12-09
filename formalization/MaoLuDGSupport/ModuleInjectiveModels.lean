import MaoLuDGSupport.ModuleKInjectiveResolution
import MaoLuDGSupport.ModuleRHomInjective

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

def kInjectiveDerivedEquivalenceAll : KInjectiveCategory A ≌ HomotopyDerived A :=
  kInjectiveDerivedEquivalence A (hasEnoughKInjectives A)

def kInjectiveStrictDerivedEquivalenceAll : KInjectiveCategory A ≌ Derived A :=
  kInjectiveStrictDerivedEquivalence A (hasEnoughKInjectives A)

def moduleDerivedHomInjectiveEquiv (M N : LeftModule A) :
    ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj (moduleKInjectiveResolution N).target) ≃ₗ[R]
      ((strictToHomotopyDerived A).obj M ⟶ (strictToHomotopyDerived A).obj N) :=
  (moduleKInjectiveResolution N).homEquiv A M

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def injectiveRHomAll : (Derived A)ᵒᵖ ⥤ Derived A ⥤ DerivedCategory (ModuleCat R) :=
  injectiveRHom A (hasEnoughKInjectives A)

def RHomViaInjectiveResolution (N : LeftModule A) : (Derived A)ᵒᵖ ⥤ DerivedCategory (ModuleCat R) :=
  (moduleKInjectiveResolution N).derivedHom

end DGAlgebra
