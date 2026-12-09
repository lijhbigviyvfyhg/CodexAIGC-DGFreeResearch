import MaoLuTensorAction.Support.BimoduleHomAction

universe u
set_option maxHeartbeats 400000
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem bimoduleHomModule_action (P : Bimod A B) (N : LeftModule A) :
    actionMap ((bimoduleHomModuleFunctor P).obj N) =
      bimoduleRightActionCurry P ▷ moduleHomComplex (InternalBimodule.toLeftModule P) N ≫
        moduleEnrichedComposition (InternalBimodule.toLeftModule P) (InternalBimodule.toLeftModule P) N := rfl

theorem bimoduleHomModule_action_uncurry (P : Bimod A B) (N : LeftModule A) :
    moduleTensorUncurry (M := InternalBimodule.toLeftModule P) (N := N)
        (actionMap ((bimoduleHomModuleFunctor P).obj N)) =
      (InternalModule.rightTensorAssocIso (InternalBimodule.toLeftModule P) B.X
        (moduleHomComplex (InternalBimodule.toLeftModule P) N)).inv ≫
        InternalModule.rightTensorMap (InternalBimodule.rightActionHom P)
          (𝟙 (moduleHomComplex (InternalBimodule.toLeftModule P) N)) ≫
            moduleHomEvaluation (InternalBimodule.toLeftModule P) N := by
  let L := InternalBimodule.toLeftModule P
  let H := moduleHomComplex L N
  let D := moduleHomComplex L L
  let κ : B.X ⟶ D := bimoduleRightActionCurry P
  let E : P.X ⊗ D ⟶ P.X := (moduleHomEvaluation L L).hom
  let V : P.X ⊗ H ⟶ N.X := (moduleHomEvaluation L N).hom
  rw [bimoduleHomModule_action, moduleTensorUncurry_precomp,
    moduleEnrichedComposition, moduleTensorUncurry_curry]
  have hb := congrArg Mod_.Hom.hom (moduleTensorCurry_evaluation (InternalBimodule.rightActionHom P))
  change (𝟙 P.X ⊗ₘ κ) ≫ E = P.actRight at hb
  rw [id_tensorHom] at hb
  apply Mod_.hom_ext
  change (𝟙 P.X ⊗ₘ (κ ▷ H)) ≫ (α_ P.X D H).inv ≫ (E ⊗ₘ 𝟙 H) ≫ V =
    (α_ P.X B.X H).inv ≫ (P.actRight ⊗ₘ 𝟙 H) ≫ V
  rw [id_tensorHom, tensorHom_id, tensorHom_id]
  erw [associator_inv_naturality_middle_assoc P.X κ H]
  rw [← comp_whiskerRight_assoc, hb]

theorem bimoduleHomModule_uncurry_action_precomp (P : Bimod A B) (M : LeftModule A)
    (N : LeftModule B) (g : N.X ⟶ ((bimoduleHomModuleFunctor P).obj M).X) :
    moduleTensorUncurry (M := InternalBimodule.toLeftModule P) (N := M)
        ((B.X ◁ g) ≫ actionMap ((bimoduleHomModuleFunctor P).obj M)) =
      (InternalModule.rightTensorAssocIso (InternalBimodule.toLeftModule P) B.X N.X).inv ≫
        InternalModule.rightTensorMap (InternalBimodule.rightActionHom P) (𝟙 N.X) ≫
          moduleTensorUncurry (M := InternalBimodule.toLeftModule P) (N := M) g := by
  rw [moduleTensorUncurry_precomp, bimoduleHomModule_action_uncurry]
  rw [moduleTensorUncurry_eq_evaluation g]
  apply Mod_.hom_ext
  let H := moduleHomComplex (InternalBimodule.toLeftModule P) M
  let V : P.X ⊗ H ⟶ M.X := (moduleHomEvaluation (InternalBimodule.toLeftModule P) M).hom
  change (𝟙 P.X ⊗ₘ (B.X ◁ g)) ≫ (α_ P.X B.X H).inv ≫ (P.actRight ⊗ₘ 𝟙 H) ≫ V =
    (α_ P.X B.X N.X).inv ≫ (P.actRight ⊗ₘ 𝟙 N.X) ≫ ((𝟙 P.X ⊗ₘ g) ≫ V)
  simp only [id_tensorHom, tensorHom_id]
  erw [associator_inv_naturality_right_assoc P.X B.X g, whisker_exchange_assoc P.actRight g]

end DGAlgebra
