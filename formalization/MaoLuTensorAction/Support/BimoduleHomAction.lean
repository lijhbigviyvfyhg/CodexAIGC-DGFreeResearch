import MaoLuTensorAction.Support.ModuleEndAlgebra

universe u
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleRightActionCurry (P : Bimod A B) : B.X ⟶ (moduleEndAlgebra (InternalBimodule.toLeftModule P)).X :=
  moduleTensorCurry (InternalBimodule.rightActionHom P)

theorem bimoduleRightActionCurry_unit (P : Bimod A B) :
    η[B.X] ≫ bimoduleRightActionCurry P = η[(moduleEndAlgebra (InternalBimodule.toLeftModule P)).X] := by
  let L := InternalBimodule.toLeftModule P
  change η[B.X] ≫ moduleTensorCurry (InternalBimodule.rightActionHom P) = moduleEnrichedIdentity L
  apply (moduleTensorHomEquiv L (𝟙_ (Complex.{u,u} R)) L).symm.injective
  change moduleTensorUncurry (η[B.X] ≫ moduleTensorCurry (InternalBimodule.rightActionHom P)) =
    moduleTensorUncurry (moduleEnrichedIdentity L)
  rw [moduleTensorUncurry_precomp, moduleTensorUncurry_curry,
    moduleEnrichedIdentity, moduleTensorUncurry_curry]
  apply Mod_.hom_ext
  change (𝟙 P.X ⊗ₘ η[B.X]) ≫ P.actRight = (ρ_ P.X).hom
  rw [id_tensorHom]
  exact P.actRight_one

theorem bimoduleRightActionCurry_mul (P : Bimod A B) :
    μ[B.X] ≫ bimoduleRightActionCurry P = (bimoduleRightActionCurry P ⊗ₘ bimoduleRightActionCurry P) ≫
      μ[(moduleEndAlgebra (InternalBimodule.toLeftModule P)).X] := by
  let L := InternalBimodule.toLeftModule P
  let H := moduleHomComplex L L
  let κ : B.X ⟶ H := bimoduleRightActionCurry P
  let E : P.X ⊗ H ⟶ P.X := (moduleHomEvaluation L L).hom
  change μ[B.X] ≫ moduleTensorCurry (InternalBimodule.rightActionHom P) =
    (κ ⊗ₘ κ) ≫ moduleEnrichedComposition L L L
  apply (moduleTensorHomEquiv L (B.X ⊗ B.X) L).symm.injective
  change moduleTensorUncurry (μ[B.X] ≫ moduleTensorCurry (InternalBimodule.rightActionHom P)) =
    moduleTensorUncurry ((κ ⊗ₘ κ) ≫ moduleEnrichedComposition L L L)
  rw [moduleTensorUncurry_precomp, moduleTensorUncurry_curry, moduleTensorUncurry_precomp,
    moduleEnrichedComposition, moduleTensorUncurry_curry]
  have hb := congrArg Mod_.Hom.hom (moduleTensorCurry_evaluation (InternalBimodule.rightActionHom P))
  change (𝟙 P.X ⊗ₘ κ) ≫ E = P.actRight at hb
  rw [id_tensorHom] at hb
  apply Mod_.hom_ext
  change (𝟙 P.X ⊗ₘ μ[B.X]) ≫ P.actRight =
    (𝟙 P.X ⊗ₘ (κ ⊗ₘ κ)) ≫ (α_ P.X H H).inv ≫ (E ⊗ₘ 𝟙 H) ≫ E
  rw [id_tensorHom, id_tensorHom, tensorHom_id]
  erw [tensor_double_evaluation κ E]
  rw [hb]
  exact P.right_assoc

def bimoduleRightActionEndHom (P : Bimod A B) : B ⟶ moduleEndAlgebra (InternalBimodule.toLeftModule P) :=
  Mon_.Hom.mk' (bimoduleRightActionCurry P) (bimoduleRightActionCurry_unit P) (bimoduleRightActionCurry_mul P)

def bimoduleHomModuleFunctor (P : Bimod A B) : LeftModule A ⥤ LeftModule B :=
  moduleEndHomFunctor (InternalBimodule.toLeftModule P) ⋙ restrictScalars (bimoduleRightActionEndHom P)

theorem bimoduleHomModuleFunctor_obj_X (P : Bimod A B) (N : LeftModule A) :
    ((bimoduleHomModuleFunctor P).obj N).X = moduleHomComplex (InternalBimodule.toLeftModule P) N := rfl

theorem bimoduleHomModuleFunctor_map_hom (P : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    ((bimoduleHomModuleFunctor P).map f).hom = moduleHomPostcomp (InternalBimodule.toLeftModule P) f :=
  moduleEnrichedHomWhiskerLeft (InternalBimodule.toLeftModule P) f

def bimoduleHomModuleForgetIso (P : Bimod A B) :
    bimoduleHomModuleFunctor P ⋙ forgetModule B ≅ moduleHomCovariant (InternalBimodule.toLeftModule P) :=
  moduleEndHomForgetIso (InternalBimodule.toLeftModule P)

end DGAlgebra
