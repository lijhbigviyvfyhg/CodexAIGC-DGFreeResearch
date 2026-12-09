import MaoLuTensorAction.Support.BimoduleTensorHomLinear
import MaoLuScalarSupport.RelativeTensorHomComplex
import MaoLuScalarSupport.RelativeTensorAssocNaturality
import MaoLuTensorAction.Support.InternalBimoduleForgetLeft

universe u
set_option maxHeartbeats 100000
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleRightModule (P : Bimod B A) : RightModule A := InternalBimodule.forgetLeftObj P

theorem bimoduleTensor_map_hom (P : Bimod B A) {M N : LeftModule A} (f : M ⟶ N) :
    ((bimoduleTensorModuleFunctor P).map f).hom = relativeTensorMap (𝟙 (bimoduleRightModule P)) f := by
  apply relativeTensor_hom_ext (bimoduleRightModule P) M
  change bimoduleTensorπ P M ≫ ((bimoduleTensorModuleFunctor P).map f).hom =
    relativeTensorπ (bimoduleRightModule P) M ≫ relativeTensorMap (𝟙 (bimoduleRightModule P)) f
  rw [bimoduleTensorπ_map, relativeTensorπ_map]
  simp only [Bimod.id_hom', id_tensorHom]
  rfl

def bimoduleTensorUnderlyingIso (P : Bimod B A) :
    bimoduleTensorModuleFunctor P ⋙ forgetModule B ≅ relativeTensorCovariant (bimoduleRightModule P) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    change ((bimoduleTensorModuleFunctor P).map f).hom ≫ 𝟙 _ =
      𝟙 _ ≫ relativeTensorMap (𝟙 (bimoduleRightModule P)) f
    rw [Category.comp_id, Category.id_comp]
    exact bimoduleTensor_map_hom P f)

@[reassoc]
theorem bimoduleTensorUnderlyingIso_π (P : Bimod B A) (M : LeftModule A) :
    bimoduleTensorπ P M ≫ (bimoduleTensorUnderlyingIso P).hom.app M = relativeTensorπ (bimoduleRightModule P) M := by
  change bimoduleTensorπ P M ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

@[reassoc]
theorem bimoduleTensorUnderlyingIso_inv_π (P : Bimod B A) (M : LeftModule A) :
    relativeTensorπ (bimoduleRightModule P) M ≫ (bimoduleTensorUnderlyingIso P).inv.app M = bimoduleTensorπ P M := by
  change relativeTensorπ (bimoduleRightModule P) M ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

@[reassoc]
theorem bimoduleTensorUnderlyingIso_hom_naturality (P : Bimod B A) {M N : LeftModule A} (f : M ⟶ N) :
    ((bimoduleTensorModuleFunctor P).map f).hom ≫ (bimoduleTensorUnderlyingIso P).hom.app N =
      (bimoduleTensorUnderlyingIso P).hom.app M ≫ relativeTensorMap (𝟙 (bimoduleRightModule P)) f :=
  (bimoduleTensorUnderlyingIso P).hom.naturality f

@[reassoc]
theorem bimoduleTensorUnderlyingIso_inv_naturality (P : Bimod B A) {M N : LeftModule A} (f : M ⟶ N) :
    relativeTensorMap (𝟙 (bimoduleRightModule P)) f ≫ (bimoduleTensorUnderlyingIso P).inv.app N =
      (bimoduleTensorUnderlyingIso P).inv.app M ≫ ((bimoduleTensorModuleFunctor P).map f).hom :=
  (bimoduleTensorUnderlyingIso P).inv.naturality f

def bimoduleTensorStrengthUnderlyingIso (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    ((bimoduleTensorModuleFunctor P).obj (InternalModule.rightTensor M T)).X ≅
      ((bimoduleTensorModuleFunctor P).obj M).X ⊗ T :=
  (bimoduleTensorUnderlyingIso P).app (InternalModule.rightTensor M T) ≪≫
    (relativeTensorRightTensorIso (bimoduleRightModule P) M T).symm ≪≫
      tensorIso ((bimoduleTensorUnderlyingIso P).app M).symm (Iso.refl T)

@[reassoc]
theorem bimoduleTensorStrengthUnderlyingIso_π (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    bimoduleTensorπ P (InternalModule.rightTensor M T) ≫ (bimoduleTensorStrengthUnderlyingIso P M T).hom =
      (α_ P.X M.X T).inv ≫ (bimoduleTensorπ P M ▷ T) := by
  simp only [bimoduleTensorStrengthUnderlyingIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Iso.refl_hom, tensorHom_id]
  erw [bimoduleTensorUnderlyingIso_π_assoc P (InternalModule.rightTensor M T)]
  erw [relativeTensorRightTensorInv_π_assoc (bimoduleRightModule P) M T]
  erw [← comp_whiskerRight, bimoduleTensorUnderlyingIso_inv_π P M]
  rfl

theorem bimoduleTensorStrengthUnderlyingIso_inv (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (bimoduleTensorStrengthUnderlyingIso P M T).inv =
      (bimoduleTensorUnderlyingIso P).hom.app M ▷ T ≫
        relativeTensorRightTensorHom (bimoduleRightModule P) M T ≫
          (bimoduleTensorUnderlyingIso P).inv.app (InternalModule.rightTensor M T) := by
  simp only [bimoduleTensorStrengthUnderlyingIso, Iso.trans_inv, Iso.symm_inv, tensorIso_inv,
    Iso.refl_inv, tensorHom_id, Category.assoc]
  rfl

def bimoduleTensorStrengthUnderlyingFunctorIso (P : Bimod B A) (M : LeftModule A) :
    tensorLeft (((bimoduleTensorModuleFunctor P).obj M).X) ≅
      (InternalModule.tensorArgumentFunctor M ⋙ bimoduleTensorModuleFunctor P) ⋙ forgetModule B :=
  (curriedTensor (Complex.{u,u} R)).mapIso ((bimoduleTensorUnderlyingIso P).app M) ≪≫
    relativeTensorRightTensorFunctorIso (bimoduleRightModule P) M ≪≫
      Functor.isoWhiskerLeft (InternalModule.tensorArgumentFunctor M) (bimoduleTensorUnderlyingIso P).symm ≪≫
        (Functor.associator _ _ _).symm

theorem bimoduleTensorStrengthUnderlyingFunctorIso_hom_app (P : Bimod B A) (M : LeftModule A)
    (T : Complex.{u,u} R) :
    (bimoduleTensorStrengthUnderlyingFunctorIso P M).hom.app T =
      (bimoduleTensorStrengthUnderlyingIso P M T).inv := by
  change ((bimoduleTensorUnderlyingIso P).hom.app M ▷ T) ≫
    relativeTensorRightTensorHom (bimoduleRightModule P) M T ≫
      (bimoduleTensorUnderlyingIso P).inv.app (InternalModule.rightTensor M T) ≫ 𝟙 _ = _
  rw [Category.comp_id, bimoduleTensorStrengthUnderlyingIso_inv P M T]

@[reassoc]
theorem bimoduleTensorStrengthUnderlyingIso_inv_naturality (P : Bimod B A) (M : LeftModule A)
    {T S : Complex.{u,u} R} (f : T ⟶ S) :
    (((bimoduleTensorModuleFunctor P).obj M).X ◁ f) ≫ (bimoduleTensorStrengthUnderlyingIso P M S).inv =
      (bimoduleTensorStrengthUnderlyingIso P M T).inv ≫
        ((bimoduleTensorModuleFunctor P).map (InternalModule.rightTensorMap (𝟙 M) f)).hom := by
  have h := (bimoduleTensorStrengthUnderlyingFunctorIso P M).hom.naturality f
  dsimp only [Functor.comp_map, tensorLeft, curriedTensor, InternalModule.tensorArgumentFunctor,
    Mod_.forget] at h
  rw [bimoduleTensorStrengthUnderlyingFunctorIso_hom_app P M S,
    bimoduleTensorStrengthUnderlyingFunctorIso_hom_app P M T] at h
  exact h

@[reassoc]
theorem bimoduleTensorStrengthUnderlyingIso_inv_naturality_modules (P : Bimod B A) {M M' : LeftModule A}
    (f : M ⟶ M') (T : Complex.{u,u} R) :
    (((bimoduleTensorModuleFunctor P).map f).hom ▷ T) ≫ (bimoduleTensorStrengthUnderlyingIso P M' T).inv =
      (bimoduleTensorStrengthUnderlyingIso P M T).inv ≫
        ((bimoduleTensorModuleFunctor P).map (InternalModule.rightTensorMap f (𝟙 T))).hom := by
  rw [bimoduleTensorStrengthUnderlyingIso_inv P M' T, bimoduleTensorStrengthUnderlyingIso_inv P M T]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, bimoduleTensorUnderlyingIso_hom_naturality P f, comp_whiskerRight_assoc,
    relativeTensorRightTensorHom_naturality_modules_assoc (𝟙 (bimoduleRightModule P)) f T,
    bimoduleTensorUnderlyingIso_inv_naturality P (InternalModule.rightTensorMap f (𝟙 T))]

end DGAlgebra
