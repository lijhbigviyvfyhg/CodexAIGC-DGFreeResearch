import MaoLuTensorAction.Support.BimoduleTensorHomAdjunction
import MaoLuScalarSupport.AdjunctionAdditive
import Mathlib.CategoryTheory.Adjunction.Limits

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

instance bimoduleHomModuleFunctor_additive (P : Bimod A B) : (bimoduleHomModuleFunctor P).Additive where
  map_add := by
    intro N N' f g
    apply Mod_.hom_ext
    rw [bimoduleHomModuleFunctor_map_hom, leftModule_add_hom,
      bimoduleHomModuleFunctor_map_hom, bimoduleHomModuleFunctor_map_hom]
    exact (moduleHomCovariant (InternalBimodule.toLeftModule P)).map_add (f := f) (g := g)

instance bimoduleHomModuleFunctor_linear (P : Bimod A B) : (bimoduleHomModuleFunctor P).Linear R where
  map_smul f r := by
    apply Mod_.hom_ext
    rw [bimoduleHomModuleFunctor_map_hom, leftModule_smul_hom, bimoduleHomModuleFunctor_map_hom]
    exact (moduleHomCovariant (InternalBimodule.toLeftModule P)).map_smul r f

instance bimoduleTensorModuleFunctor_additive (P : Bimod A B) : (bimoduleTensorModuleFunctor P).Additive :=
  adjunction_left_additive (bimoduleTensorHomAdjunction P)

instance bimoduleTensorModuleFunctor_linear (P : Bimod A B) : (bimoduleTensorModuleFunctor P).Linear R :=
  adjunction_left_linear R (bimoduleTensorHomAdjunction P)

def bimoduleTensorHomLinearEquiv (P : Bimod A B) (N : LeftModule B) (M : LeftModule A) :
    ((bimoduleTensorModuleFunctor P).obj N ⟶ M) ≃ₗ[R] (N ⟶ (bimoduleHomModuleFunctor P).obj M) :=
  adjunctionHomLinearEquiv R (bimoduleTensorHomAdjunction P) N M

instance bimoduleTensorModuleFunctor_isLeftAdjoint (P : Bimod A B) :
    (bimoduleTensorModuleFunctor P).IsLeftAdjoint := (bimoduleTensorHomAdjunction P).isLeftAdjoint

instance bimoduleHomModuleFunctor_isRightAdjoint (P : Bimod A B) :
    (bimoduleHomModuleFunctor P).IsRightAdjoint := (bimoduleTensorHomAdjunction P).isRightAdjoint

instance bimoduleTensorModuleFunctor_preservesColimits (P : Bimod A B) :
    Limits.PreservesColimitsOfSize.{u, u} (bimoduleTensorModuleFunctor P) := inferInstance

instance bimoduleHomModuleFunctor_preservesLimits (P : Bimod A B) :
    Limits.PreservesLimitsOfSize.{u, u} (bimoduleHomModuleFunctor P) := inferInstance

end DGAlgebra
