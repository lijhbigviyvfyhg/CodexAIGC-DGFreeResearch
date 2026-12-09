import MaoLuTensorAction.Support.BimoduleTensorUnderlying

universe u
set_option maxHeartbeats 100000
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleTensorRightTensorProjection (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    InternalModule.rightTensor (InternalBimodule.toLeftModule P) (M.X ⊗ T) ⟶
      InternalModule.rightTensor ((bimoduleTensorModuleFunctor P).obj M) T :=
  (InternalModule.rightTensorAssocIso (InternalBimodule.toLeftModule P) M.X T).inv ≫
    InternalModule.rightTensorMap (bimoduleTensorProjection P M) (𝟙 T)

theorem bimoduleTensorRightTensorProjection_hom (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (bimoduleTensorRightTensorProjection P M T).hom = (α_ P.X M.X T).inv ≫ (bimoduleTensorπ P M ▷ T) := by
  change (α_ P.X M.X T).inv ≫ (bimoduleTensorπ P M ⊗ₘ 𝟙 T) = _
  rw [tensorHom_id]

theorem bimoduleTensorRightTensorProjection_balanced (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (P.actRight ▷ (M.X ⊗ T)) ≫ (bimoduleTensorRightTensorProjection P M T).hom =
      (α_ P.X A.X (M.X ⊗ T)).hom ≫ P.X ◁ actionMap (InternalModule.rightTensor M T) ≫
        (bimoduleTensorRightTensorProjection P M T).hom := by
  rw [bimoduleTensorRightTensorProjection_hom P M T]
  have h := congrArg (fun k : (P.X ⊗ A.X) ⊗ (InternalModule.rightTensor M T).X ⟶
      ((bimoduleTensorModuleFunctor P).obj (InternalModule.rightTensor M T)).X =>
        k ≫ (bimoduleTensorStrengthUnderlyingIso P M T).hom)
    (bimoduleTensor_balanced P (InternalModule.rightTensor M T))
  simpa only [Category.assoc, bimoduleTensorStrengthUnderlyingIso_π P M T] using h

def bimoduleTensorComparison (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (bimoduleTensorModuleFunctor P).obj (InternalModule.rightTensor M T) ⟶
      InternalModule.rightTensor ((bimoduleTensorModuleFunctor P).obj M) T :=
  bimoduleTensorDesc P (InternalModule.rightTensor M T)
    (bimoduleTensorRightTensorProjection P M T) (bimoduleTensorRightTensorProjection_balanced P M T)

@[reassoc]
theorem bimoduleTensorComparison_π (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    bimoduleTensorπ P (InternalModule.rightTensor M T) ≫ (bimoduleTensorComparison P M T).hom =
      (α_ P.X M.X T).inv ≫ (bimoduleTensorπ P M ▷ T) :=
  (bimoduleTensorπ_desc P (InternalModule.rightTensor M T)
    (bimoduleTensorRightTensorProjection P M T) (bimoduleTensorRightTensorProjection_balanced P M T)).trans
      (bimoduleTensorRightTensorProjection_hom P M T)

theorem bimoduleTensorComparison_hom (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (bimoduleTensorComparison P M T).hom = (bimoduleTensorStrengthUnderlyingIso P M T).hom := by
  apply (cancel_epi (bimoduleTensorπ P (InternalModule.rightTensor M T))).1
  rw [bimoduleTensorComparison_π P M T, bimoduleTensorStrengthUnderlyingIso_π P M T]

def bimoduleTensorRightTensorIso (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (bimoduleTensorModuleFunctor P).obj (InternalModule.rightTensor M T) ≅
      InternalModule.rightTensor ((bimoduleTensorModuleFunctor P).obj M) T := by
  let e := bimoduleTensorStrengthUnderlyingIso P M T
  letI : Mod_Class B.X (((bimoduleTensorModuleFunctor P).obj (InternalModule.rightTensor M T)).X) :=
    ((bimoduleTensorModuleFunctor P).obj (InternalModule.rightTensor M T)).mod
  letI : Mod_Class B.X (((bimoduleTensorModuleFunctor P).obj M).X ⊗ T) :=
    (InternalModule.rightTensor ((bimoduleTensorModuleFunctor P).obj M) T).mod
  letI : IsMod_Hom B.X e.hom := by
    change IsMod_Hom B.X (bimoduleTensorStrengthUnderlyingIso P M T).hom
    rw [← bimoduleTensorComparison_hom P M T]
    infer_instance
  exact InternalModule.isoOfUnderlyingIso e

@[simp]
theorem bimoduleTensorRightTensorIso_hom_hom (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (bimoduleTensorRightTensorIso P M T).hom.hom = (bimoduleTensorStrengthUnderlyingIso P M T).hom := rfl

@[simp]
theorem bimoduleTensorRightTensorIso_inv_hom (P : Bimod B A) (M : LeftModule A) (T : Complex.{u,u} R) :
    (bimoduleTensorRightTensorIso P M T).inv.hom = (bimoduleTensorStrengthUnderlyingIso P M T).inv := rfl

def bimoduleTensorRightTensorFunctorIso (P : Bimod B A) (M : LeftModule A) :
    InternalModule.tensorArgumentFunctor ((bimoduleTensorModuleFunctor P).obj M) ≅
      InternalModule.tensorArgumentFunctor M ⋙ bimoduleTensorModuleFunctor P :=
  NatIso.ofComponents (fun T => (bimoduleTensorRightTensorIso P M T).symm) (by
    intro T S f
    apply Mod_.hom_ext
    change (𝟙 ((bimoduleTensorModuleFunctor P).obj M).X ⊗ₘ f) ≫ (bimoduleTensorRightTensorIso P M S).inv.hom =
      (bimoduleTensorRightTensorIso P M T).inv.hom ≫
        ((bimoduleTensorModuleFunctor P).map (InternalModule.rightTensorMap (𝟙 M) f)).hom
    rw [id_tensorHom, bimoduleTensorRightTensorIso_inv_hom, bimoduleTensorRightTensorIso_inv_hom]
    exact bimoduleTensorStrengthUnderlyingIso_inv_naturality P M f)

@[reassoc]
theorem bimoduleTensorRightTensorIso_inv_naturality_modules (P : Bimod B A) {M M' : LeftModule A}
    (f : M ⟶ M') (T : Complex.{u,u} R) :
    InternalModule.rightTensorMap ((bimoduleTensorModuleFunctor P).map f) (𝟙 T) ≫
      (bimoduleTensorRightTensorIso P M' T).inv =
        (bimoduleTensorRightTensorIso P M T).inv ≫
          (bimoduleTensorModuleFunctor P).map (InternalModule.rightTensorMap f (𝟙 T)) := by
  apply Mod_.hom_ext
  change (((bimoduleTensorModuleFunctor P).map f).hom ⊗ₘ 𝟙 T) ≫
    (bimoduleTensorRightTensorIso P M' T).inv.hom =
      (bimoduleTensorRightTensorIso P M T).inv.hom ≫
        ((bimoduleTensorModuleFunctor P).map (InternalModule.rightTensorMap f (𝟙 T))).hom
  rw [tensorHom_id, bimoduleTensorRightTensorIso_inv_hom, bimoduleTensorRightTensorIso_inv_hom]
  exact bimoduleTensorStrengthUnderlyingIso_inv_naturality_modules P f T

@[reassoc]
theorem bimoduleTensorRightTensorIso_inv_naturality (P : Bimod B A) (M : LeftModule A)
    {T S : Complex.{u,u} R} (f : T ⟶ S) :
    InternalModule.rightTensorMap (𝟙 ((bimoduleTensorModuleFunctor P).obj M)) f ≫
      (bimoduleTensorRightTensorIso P M S).inv =
        (bimoduleTensorRightTensorIso P M T).inv ≫
          (bimoduleTensorModuleFunctor P).map (InternalModule.rightTensorMap (𝟙 M) f) :=
  (bimoduleTensorRightTensorFunctorIso P M).hom.naturality f

end DGAlgebra
