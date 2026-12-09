import MaoLuTensorAction.Support.BimoduleTensorHomAdjunction
import MaoLuScalarSupport.InternalBimoduleRestrictionTensor
import MaoLuDGSupport.ModuleCofreeAdjunction
import MaoLuScalarSupport.ModuleRestrictionHomotopy
import MaoLuScalarSupport.AdjunctionAdditive
import Mathlib.CategoryTheory.Adjunction.Limits

universe u
set_option maxHeartbeats 400000
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def coinductionBimodule (u : A ⟶ B) : Bimod A B :=
  InternalBimodule.restrictLeftObj u (Bimod.regular B)

def coinductionModuleFunctor (u : A ⟶ B) : LeftModule A ⥤ LeftModule B :=
  bimoduleHomModuleFunctor (coinductionBimodule u)

theorem coinductionModuleFunctor_obj_X (u : A ⟶ B) (N : LeftModule A) :
    ((coinductionModuleFunctor u).obj N).X =
      moduleHomComplex ((restrictScalars u).obj (regularModule B)) N := rfl

def coinductionTensorIso (u : A ⟶ B) (N : LeftModule B) :
    (bimoduleTensorModuleFunctor (coinductionBimodule u)).obj N ≅ (restrictScalars u).obj N :=
  (InternalModule.fromBimod A).mapIso
    (InternalBimodule.restrictLeftTensorIso u (Bimod.regular B) (InternalModule.toBimodObj B N) ≪≫
      (InternalBimodule.restrictLeft u).mapIso (Bimod.leftUnitorBimod (InternalModule.toBimodObj B N)))

theorem coinductionTensorIso_hom_hom (u : A ⟶ B) (N : LeftModule B) :
    (coinductionTensorIso u N).hom.hom = (regularRelativeTensorIso N).hom := by
  change 𝟙 _ ≫ (regularRelativeTensorIso N).hom = _
  exact Category.id_comp _

def coinductionTensorFunctorIso (u : A ⟶ B) :
    bimoduleTensorModuleFunctor (coinductionBimodule u) ≅ restrictScalars u :=
  NatIso.ofComponents (coinductionTensorIso u) (by
    intro N N' f
    apply Mod_.hom_ext
    change ((bimoduleTensorModuleFunctor (coinductionBimodule u)).map f).hom ≫
      (coinductionTensorIso u N').hom.hom = (coinductionTensorIso u N).hom.hom ≫ f.hom
    rw [coinductionTensorIso_hom_hom, coinductionTensorIso_hom_hom]
    apply coequalizer.hom_ext
    change bimoduleTensorπ (coinductionBimodule u) N ≫
        (((bimoduleTensorModuleFunctor (coinductionBimodule u)).map f).hom ≫ (regularRelativeTensorIso N').hom) =
      (relativeTensorπ (rightRegularModule B) N) ≫ ((regularRelativeTensorIso N).hom ≫ f.hom)
    rw [← Category.assoc, bimoduleTensorπ_map, Category.assoc]
    change (B.X ◁ f.hom) ≫ (relativeTensorπ (rightRegularModule B) N' ≫ (regularRelativeTensorIso N').hom) =
      relativeTensorπ (rightRegularModule B) N ≫ ((regularRelativeTensorIso N).hom ≫ f.hom)
    rw [relativeTensorπ_regularRelativeTensorIso, ← Category.assoc, relativeTensorπ_regularRelativeTensorIso]
    exact (IsMod_Hom.smul_hom (A := B.X) (f := f.hom)).symm)

def coinductionModuleAdjunction (u : A ⟶ B) : restrictScalars u ⊣ coinductionModuleFunctor u :=
  (bimoduleTensorHomAdjunction (coinductionBimodule u)).ofNatIsoLeft (coinductionTensorFunctorIso u)

instance coinductionModuleFunctor_additive (u : A ⟶ B) : (coinductionModuleFunctor u).Additive :=
  adjunction_right_additive (coinductionModuleAdjunction u)

instance coinductionModuleFunctor_linear (u : A ⟶ B) : (coinductionModuleFunctor u).Linear R :=
  adjunction_right_linear R (coinductionModuleAdjunction u)

instance coinductionModuleFunctor_isRightAdjoint (u : A ⟶ B) :
    (coinductionModuleFunctor u).IsRightAdjoint := (coinductionModuleAdjunction u).isRightAdjoint

instance restrictScalars_isLeftAdjoint (u : A ⟶ B) : (restrictScalars u).IsLeftAdjoint :=
  (coinductionModuleAdjunction u).isLeftAdjoint

instance coinductionModuleFunctor_preservesLimits (u : A ⟶ B) :
    Limits.PreservesLimitsOfSize.{u, u} (coinductionModuleFunctor u) := inferInstance

instance restrictScalars_preservesColimits (u : A ⟶ B) :
    Limits.PreservesColimitsOfSize.{u, u} (restrictScalars u) := inferInstance

def coinductionModuleHomLinearEquiv (u : A ⟶ B) (N : LeftModule B) (M : LeftModule A) :
    ((restrictScalars u).obj N ⟶ M) ≃ₗ[R] (N ⟶ (coinductionModuleFunctor u).obj M) :=
  adjunctionHomLinearEquiv R (coinductionModuleAdjunction u) N M

end DGAlgebra
