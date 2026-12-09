import DGAlgebra.ModuleKProjectiveResolution
import DGAlgebra.ModuleRHomProjective

/-! The projective derived model and Hom bifunctor without an enough-resolutions hypothesis. -/

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

def kProjectiveDerivedEquivalenceAll : KProjectiveCategory A ≌ HomotopyDerived A :=
  kProjectiveDerivedEquivalence A (hasEnoughKProjectives A)

def kProjectiveStrictDerivedEquivalenceAll : KProjectiveCategory A ≌ Derived A :=
  kProjectiveStrictDerivedEquivalence A (hasEnoughKProjectives A)

def moduleDerivedHomEquiv (M N : LeftModule A) :
    ((toModuleHomotopy A).obj (moduleKProjectiveResolution M).source ⟶
      (toModuleHomotopy A).obj N) ≃ₗ[R]
        ((strictToHomotopyDerived A).obj M ⟶ (strictToHomotopyDerived A).obj N) :=
  (moduleKProjectiveResolution M).homEquiv A N

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def RHom : (Derived A)ᵒᵖ ⥤ Derived A ⥤ DerivedCategory (ModuleCat R) :=
  projectiveRHom A (hasEnoughKProjectives A)

def RHomFactors :
    (kProjectiveStrictDerivedEquivalenceAll A).functor.op ⋙ RHom A ≅
      kProjectiveHomDerivedFamily A :=
  projectiveRHomFactors A (hasEnoughKProjectives A)

def RHomViaResolution (M : LeftModule A) : Derived A ⥤ DerivedCategory (ModuleCat R) :=
  (moduleKProjectiveResolution M).derivedHom

end DGAlgebra
