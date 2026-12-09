import MaoLuScalarSupport.ModuleInductionAdjunction
import MaoLuScalarSupport.InternalInductionTensor
import MaoLuScalarSupport.RelativeTensorHomComplex
import MaoLuScalarSupport.RelativeTensorAssocNaturality

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def inductionRightModule (u : A ⟶ B) : RightModule A :=
  InternalModule.toRightBimodObj A (InternalBimodule.toRightModule (inductionBimodule u))

theorem inductionModule_map_hom (u : A ⟶ B) {M N : LeftModule A} (f : M ⟶ N) :
    ((inductionModuleFunctor u).map f).hom = relativeTensorMap (𝟙 (inductionRightModule u)) f := by
  apply relativeTensor_hom_ext (inductionRightModule u) M
  change inductionModuleπ u M ≫ ((inductionModuleFunctor u).map f).hom =
    relativeTensorπ (inductionRightModule u) M ≫ relativeTensorMap (𝟙 (inductionRightModule u)) f
  rw [inductionModuleπ_map, relativeTensorπ_map]
  simp only [Bimod.id_hom', id_tensorHom]
  rfl

theorem inductionTensorComparison_hom (u : A ⟶ B) (M : LeftModule A) (T : Complex.{u,u} R) :
    (InternalInduction.tensorComparison u M T).hom =
      relativeTensorRightTensorInv (inductionRightModule u) M T := by
  apply relativeTensor_hom_ext (inductionRightModule u) (InternalModule.rightTensor M T)
  change InternalInduction.tensorπ u (InternalModule.rightTensor M T) ≫
    (InternalInduction.tensorComparison u M T).hom =
      relativeTensorπ (inductionRightModule u) (InternalModule.rightTensor M T) ≫
        relativeTensorRightTensorInv (inductionRightModule u) M T
  rw [InternalInduction.tensorπ_tensorComparison, relativeTensorRightTensorInv_π]
  rfl

def inductionRightTensorIso (u : A ⟶ B) (M : LeftModule A) (T : Complex.{u,u} R) :
    (inductionModuleFunctor u).obj (InternalModule.rightTensor M T) ≅
      InternalModule.rightTensor ((inductionModuleFunctor u).obj M) T := by
  let e : ((inductionModuleFunctor u).obj (InternalModule.rightTensor M T)).X ≅
      (InternalModule.rightTensor ((inductionModuleFunctor u).obj M) T).X :=
    (relativeTensorRightTensorIso (inductionRightModule u) M T).symm
  letI : Mod_Class B.X (relativeTensor (inductionRightModule u) (InternalModule.rightTensor M T)) :=
    ((inductionModuleFunctor u).obj (InternalModule.rightTensor M T)).mod
  letI : Mod_Class B.X (relativeTensor (inductionRightModule u) M ⊗ T) :=
    (InternalModule.rightTensor ((inductionModuleFunctor u).obj M) T).mod
  letI : IsMod_Hom B.X e.hom := by
    change IsMod_Hom B.X (relativeTensorRightTensorInv (inductionRightModule u) M T)
    rw [← inductionTensorComparison_hom]
    infer_instance
  exact InternalModule.isoOfUnderlyingIso e

@[simp]
theorem inductionRightTensorIso_hom_hom (u : A ⟶ B) (M : LeftModule A) (T : Complex.{u,u} R) :
    (inductionRightTensorIso u M T).hom.hom =
      relativeTensorRightTensorInv (inductionRightModule u) M T := rfl

@[simp]
theorem inductionRightTensorIso_inv_hom (u : A ⟶ B) (M : LeftModule A) (T : Complex.{u,u} R) :
    (inductionRightTensorIso u M T).inv.hom =
      relativeTensorRightTensorHom (inductionRightModule u) M T := rfl

def inductionRightTensorFunctorIso (u : A ⟶ B) (M : LeftModule A) :
    InternalModule.tensorArgumentFunctor ((inductionModuleFunctor u).obj M) ≅
      InternalModule.tensorArgumentFunctor M ⋙ inductionModuleFunctor u :=
  NatIso.ofComponents (fun T => (inductionRightTensorIso u M T).symm) (by
    intro T S f
    apply Mod_.hom_ext
    change (𝟙 ((inductionModuleFunctor u).obj M).X ⊗ₘ f) ≫ (inductionRightTensorIso u M S).inv.hom =
      (inductionRightTensorIso u M T).inv.hom ≫
        ((inductionModuleFunctor u).map (InternalModule.rightTensorMap (𝟙 M) f)).hom
    rw [id_tensorHom, inductionRightTensorIso_inv_hom, inductionRightTensorIso_inv_hom,
      inductionModule_map_hom]
    exact relativeTensorRightTensorHom_naturality (inductionRightModule u) M f)

@[reassoc]
theorem inductionRightTensorIso_inv_naturality_modules (u : A ⟶ B) {M M' : LeftModule A}
    (f : M ⟶ M') (T : Complex.{u,u} R) :
    InternalModule.rightTensorMap ((inductionModuleFunctor u).map f) (𝟙 T) ≫
      (inductionRightTensorIso u M' T).inv =
        (inductionRightTensorIso u M T).inv ≫
          (inductionModuleFunctor u).map (InternalModule.rightTensorMap f (𝟙 T)) := by
  apply Mod_.hom_ext
  change (((inductionModuleFunctor u).map f).hom ⊗ₘ 𝟙 T) ≫
    (inductionRightTensorIso u M' T).inv.hom =
      (inductionRightTensorIso u M T).inv.hom ≫
        ((inductionModuleFunctor u).map (InternalModule.rightTensorMap f (𝟙 T))).hom
  rw [tensorHom_id, inductionRightTensorIso_inv_hom, inductionRightTensorIso_inv_hom,
    inductionModule_map_hom, inductionModule_map_hom]
  exact relativeTensorRightTensorHom_naturality_modules (𝟙 (inductionRightModule u)) f T

@[reassoc]
theorem inductionRightTensorIso_inv_naturality (u : A ⟶ B) (M : LeftModule A)
    {T S : Complex.{u,u} R} (f : T ⟶ S) :
    InternalModule.rightTensorMap (𝟙 ((inductionModuleFunctor u).obj M)) f ≫
      (inductionRightTensorIso u M S).inv =
        (inductionRightTensorIso u M T).inv ≫
          (inductionModuleFunctor u).map (InternalModule.rightTensorMap (𝟙 M) f) :=
  (inductionRightTensorFunctorIso u M).hom.naturality f

end DGAlgebra
