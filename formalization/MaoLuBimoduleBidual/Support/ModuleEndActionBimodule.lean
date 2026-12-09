import MaoLuTensorAction.Support.BimoduleHomAction

/-! Reconstructing a genuine bimodule from an algebra representation in an A-linear endomorphism DG algebra. -/

universe u
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A C : Algebra R}

def moduleEndActionRight (M : LeftModule A) (κ : C ⟶ moduleEndAlgebra M) :
    InternalModule.rightTensor M C.X ⟶ M := moduleTensorUncurry κ.hom

theorem moduleEndActionRight_unit (M : LeftModule A) (κ : C ⟶ moduleEndAlgebra M) :
    (M.X ◁ η[C.X]) ≫ (moduleEndActionRight M κ).hom = (ρ_ M.X).hom := by
  have h : InternalModule.rightTensorMap (𝟙 M) η[C.X] ≫ moduleEndActionRight M κ =
      (InternalModule.rightTensorUnitIso M).hom := by
    change InternalModule.rightTensorMap (𝟙 M) η[C.X] ≫ moduleTensorUncurry κ.hom = _
    rw [← moduleTensorUncurry_precomp]
    have hκ : η[C.X] ≫ κ.hom = moduleEnrichedIdentity M := IsMon_Hom.one_hom κ.hom
    rw [hκ, moduleEnrichedIdentity, moduleTensorUncurry_curry]
  have h' := congrArg Mod_.Hom.hom h
  change (𝟙 M.X ⊗ₘ η[C.X]) ≫ (moduleEndActionRight M κ).hom = (ρ_ M.X).hom at h'
  simpa only [id_tensorHom] using h'

theorem moduleEndActionRight_assoc (M : LeftModule A) (κ : C ⟶ moduleEndAlgebra M) :
    (M.X ◁ μ[C.X]) ≫ (moduleEndActionRight M κ).hom =
      (α_ M.X C.X C.X).inv ≫ ((moduleEndActionRight M κ).hom ▷ C.X) ≫
        (moduleEndActionRight M κ).hom := by
  let H := moduleHomComplex M M
  let E : M.X ⊗ H ⟶ M.X := (moduleHomEvaluation M M).hom
  have hd : (M.X ◁ (κ.hom ⊗ₘ κ.hom)) ≫ (α_ M.X H H).inv ≫ (E ▷ H) ≫ E =
      (α_ M.X C.X C.X).inv ≫ ((M.X ◁ κ.hom ≫ E) ▷ C.X) ≫ (M.X ◁ κ.hom ≫ E) :=
    tensor_double_evaluation (P := M.X) (B := C.X) (E := H) κ.hom E
  have hκ : μ[C.X] ≫ κ.hom = (κ.hom ⊗ₘ κ.hom) ≫ moduleEnrichedComposition M M M :=
    IsMon_Hom.mul_hom κ.hom
  have h := congrArg (fun t : C.X ⊗ C.X ⟶ moduleHomComplex M M => (moduleTensorUncurry t).hom) hκ
  dsimp only at h
  rw [moduleTensorUncurry_precomp, moduleTensorUncurry_precomp,
    moduleEnrichedComposition, moduleTensorUncurry_curry] at h
  change (𝟙 M.X ⊗ₘ μ[C.X]) ≫ (moduleEndActionRight M κ).hom =
    (𝟙 M.X ⊗ₘ (κ.hom ⊗ₘ κ.hom)) ≫ (α_ M.X H H).inv ≫ (E ⊗ₘ 𝟙 H) ≫ E at h
  rw [id_tensorHom, id_tensorHom, tensorHom_id] at h
  rw [hd] at h
  have ha : (M.X ◁ κ.hom) ≫ E = (moduleEndActionRight M κ).hom := by
    have he := congrArg Mod_.Hom.hom (moduleTensorUncurry_eq_evaluation κ.hom)
    change (moduleEndActionRight M κ).hom = (𝟙 M.X ⊗ₘ κ.hom) ≫ E at he
    simpa only [id_tensorHom] using he.symm
  rw [ha] at h
  exact h

def moduleEndActionBimodule (M : LeftModule A) (κ : C ⟶ moduleEndAlgebra M) : Bimod A C where
  X := M.X
  actLeft := actionMap M
  actRight := (moduleEndActionRight M κ).hom
  one_actLeft := (InternalModule.toBimodObj A M).one_actLeft
  actRight_one := moduleEndActionRight_unit M κ
  left_assoc := (InternalModule.toBimodObj A M).left_assoc
  right_assoc := moduleEndActionRight_assoc M κ
  middle_assoc := by
    have h := IsMod_Hom.smul_hom (A := A.X) (f := (moduleEndActionRight M κ).hom)
    change ((α_ A.X M.X C.X).inv ≫ actionMap M ▷ C.X) ≫ (moduleEndActionRight M κ).hom =
      (A.X ◁ (moduleEndActionRight M κ).hom) ≫ actionMap M at h
    apply (cancel_epi (α_ A.X M.X C.X).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h

end DGAlgebra
