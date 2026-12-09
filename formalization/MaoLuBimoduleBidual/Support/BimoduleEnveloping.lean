import MaoLuBimoduleBidual.Support.InternalBimoduleEnvelopingEquivalence
import MaoLuDGSupport.OppositeAlgebra
import DGAlgebra.ModuleLinear
import MaoLuBimoduleBidual.Support.LinearTransfer
import Mathlib.CategoryTheory.Preadditive.Transfer

/-! Strict DG bimodules as modules over the Koszul enveloping DG algebra. -/

universe u
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def envelopingAlgebra (B A : Algebra R) : Algebra R := B ⊗ oppositeAlgebra A

def bimoduleToEnveloping (B A : Algebra R) : Bimod B A ⥤ LeftModule (envelopingAlgebra B A) :=
  InternalBimodule.toEnvelopingModule B A

def envelopingToBimodule (B A : Algebra R) : LeftModule (envelopingAlgebra B A) ⥤ Bimod B A :=
  InternalBimodule.fromEnvelopingModule B A

def bimoduleEnvelopingEquivalence (B A : Algebra R) :
    Bimod B A ≌ LeftModule (envelopingAlgebra B A) := InternalBimodule.envelopingEquivalence B A

instance bimoduleToEnveloping_isEquivalence (B A : Algebra R) :
    (bimoduleToEnveloping B A).IsEquivalence :=
  (bimoduleEnvelopingEquivalence B A).isEquivalence_functor

instance envelopingToBimodule_isEquivalence (B A : Algebra R) :
    (envelopingToBimodule B A).IsEquivalence :=
  (bimoduleEnvelopingEquivalence B A).isEquivalence_inverse

theorem bimoduleToEnveloping_X {B A : Algebra R} (P : Bimod B A) :
    ((bimoduleToEnveloping B A).obj P).X = P.X := rfl

theorem bimoduleToEnveloping_map_hom {B A : Algebra R} {P Q : Bimod B A} (f : P ⟶ Q) :
    ((bimoduleToEnveloping B A).map f).hom = f.hom := rfl

theorem envelopingToBimodule_X {B A : Algebra R} (M : LeftModule (envelopingAlgebra B A)) :
    ((envelopingToBimodule B A).obj M).X = M.X := rfl

theorem envelopingToBimodule_map_hom {B A : Algebra R}
    {M N : LeftModule (envelopingAlgebra B A)} (f : M ⟶ N) :
    ((envelopingToBimodule B A).map f).hom = f.hom := rfl

def bimoduleToEnvelopingForgetIso (B A : Algebra R) :
    bimoduleToEnveloping B A ⋙ forgetModule (envelopingAlgebra B A) ≅ Bimod.forget B (B := A) := Iso.refl _

instance bimodulePreadditive (B A : Algebra R) : Preadditive (Bimod B A) :=
  Preadditive.ofFullyFaithful (bimoduleEnvelopingEquivalence B A).fullyFaithfulFunctor

instance bimoduleToEnveloping_additive (B A : Algebra R) : (bimoduleToEnveloping B A).Additive :=
  (bimoduleEnvelopingEquivalence B A).fullyFaithfulFunctor.additive_ofFullyFaithful

instance envelopingToBimodule_additive (B A : Algebra R) : (envelopingToBimodule B A).Additive :=
  (bimoduleEnvelopingEquivalence B A).additive_inverse_of_FullyFaithful

instance bimoduleLinear (B A : Algebra R) : Linear R (Bimod B A) :=
  linearOfFullyFaithful R (bimoduleToEnveloping B A)
    (bimoduleEnvelopingEquivalence B A).fullyFaithfulFunctor

instance bimoduleToEnveloping_linear (B A : Algebra R) : (bimoduleToEnveloping B A).Linear R :=
  linearOfFullyFaithful_functor_linear R (bimoduleToEnveloping B A)
    (bimoduleEnvelopingEquivalence B A).fullyFaithfulFunctor

instance envelopingToBimodule_linear (B A : Algebra R) : (envelopingToBimodule B A).Linear R := by
  letI : (bimoduleEnvelopingEquivalence B A).functor.Linear R := bimoduleToEnveloping_linear B A
  exact adjunction_right_linear R (bimoduleEnvelopingEquivalence B A).toAdjunction

instance bimoduleForget_additive (B A : Algebra R) : (Bimod.forget B (B := A)).Additive :=
  inferInstanceAs ((bimoduleToEnveloping B A ⋙ forgetModule (envelopingAlgebra B A)).Additive)

instance bimoduleForget_linear (B A : Algebra R) : (Bimod.forget B (B := A)).Linear R :=
  inferInstanceAs ((bimoduleToEnveloping B A ⋙ forgetModule (envelopingAlgebra B A)).Linear R)

@[simp] theorem bimodule_add_hom {B A : Algebra R} {P Q : Bimod B A} (f g : P ⟶ Q) :
    (f + g).hom = f.hom + g.hom := (Bimod.forget B (B := A)).map_add (f := f) (g := g)

@[simp] theorem bimodule_smul_hom {B A : Algebra R} {P Q : Bimod B A} (r : R) (f : P ⟶ Q) :
    (r • f).hom = r • f.hom := (Bimod.forget B (B := A)).map_smul r f

end DGAlgebra
