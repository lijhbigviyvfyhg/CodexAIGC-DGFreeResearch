import MaoLuScalarSupport.InternalInductionAdjunction
import MaoLuScalarSupport.AdjunctionAdditive
import MaoLuScalarSupport.ModuleRestrictionDerivedComparison
import Mathlib.CategoryTheory.Adjunction.Limits

universe u
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def inductionModuleAdjunction (u : A ⟶ B) : inductionModuleFunctor u ⊣ restrictScalars u :=
  InternalInduction.adjunction u

instance inductionModuleFunctor_additive (u : A ⟶ B) : (inductionModuleFunctor u).Additive :=
  adjunction_left_additive (inductionModuleAdjunction u)

instance inductionModuleFunctor_linear (u : A ⟶ B) : (inductionModuleFunctor u).Linear R :=
  adjunction_left_linear R (inductionModuleAdjunction u)

instance inductionModuleFunctor_isLeftAdjoint (u : A ⟶ B) :
    (inductionModuleFunctor u).IsLeftAdjoint := (inductionModuleAdjunction u).isLeftAdjoint

instance restrictScalars_isRightAdjoint (u : A ⟶ B) : (restrictScalars u).IsRightAdjoint :=
  (inductionModuleAdjunction u).isRightAdjoint

instance inductionModuleFunctor_preservesColimits (u : A ⟶ B) :
    PreservesColimitsOfSize.{u, u} (inductionModuleFunctor u) := inferInstance

instance restrictScalars_preservesLimits (u : A ⟶ B) :
    PreservesLimitsOfSize.{u, u} (restrictScalars u) := inferInstance

def inductionModuleHomLinearEquiv (u : A ⟶ B) (M : LeftModule A) (N : LeftModule B) :
    (M ⟶ (restrictScalars u).obj N) ≃ₗ[R] ((inductionModuleFunctor u).obj M ⟶ N) :=
  (adjunctionHomLinearEquiv R (inductionModuleAdjunction u) M N).symm

theorem inductionModuleUnit_hom (u : A ⟶ B) (M : LeftModule A) :
    ((inductionModuleAdjunction u).unit.app M).hom =
      InternalModule.freeUnit B.X M.X ≫ inductionModuleπ u M := by
  change ((InternalInduction.adjunction u).unit.app M).hom = _
  rw [InternalInduction.adjunction_unit_app]
  exact InternalInduction.unit_hom u M

@[reassoc]
theorem inductionModuleπ_counit (u : A ⟶ B) (N : LeftModule B) :
    inductionModuleπ u ((restrictScalars u).obj N) ≫
      ((inductionModuleAdjunction u).counit.app N).hom = actionMap N := by
  change InternalInduction.tensorπ u ((restrictScalars u).obj N) ≫
    (InternalInduction.lift u (𝟙 ((restrictScalars u).obj N))).hom = _
  rw [InternalInduction.tensorπ_lift]
  change (B.X ◁ 𝟙 N.X) ≫ actionMap N = actionMap N
  rw [whiskerLeft_id, Category.id_comp]

theorem inductionModuleHomLinearEquiv_comp_unit (u : A ⟶ B) (M : LeftModule A) (N : LeftModule B)
    (g : M ⟶ (restrictScalars u).obj N) :
    (inductionModuleAdjunction u).unit.app M ≫
      (restrictScalars u).map (inductionModuleHomLinearEquiv u M N g) = g := by
  exact ((inductionModuleAdjunction u).homEquiv M N).apply_symm_apply g

end DGAlgebra
