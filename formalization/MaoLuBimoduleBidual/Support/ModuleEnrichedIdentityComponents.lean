import MaoLuScalarSupport.ModuleEnrichedCategory
import MaoLuTensorAction.Support.ModuleHomEvaluationComponents

universe u
set_option maxHeartbeats 100000
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem complexRightUnitor_component_zero (K : Complex.{u,u} R) (i : ℤ) :
    (K.X i ◁ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv) ≫
        ιTensorObj K (𝟙_ (Complex.{u,u} R)) i 0 i (add_zero i) ≫ (ρ_ K).hom.f i =
      (ρ_ (K.X i)).hom := by
  have hinv : (ρ_ K).inv.f i = (ρ_ (K.X i)).inv ≫
      (K.X i ◁ (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv) ≫
        ιTensorObj K (𝟙_ (Complex.{u,u} R)) i 0 i (add_zero i) :=
    HomologicalComplex.rightUnitor'_inv K i
  have h := congrArg (fun f : K.X i ⟶ (K ⊗ 𝟙_ (Complex.{u,u} R)).X i => f ≫ (ρ_ K).hom.f i) hinv
  have hi : (ρ_ K).inv.f i ≫ (ρ_ K).hom.f i = 𝟙 (K.X i) :=
    congrArg (fun f : K ⟶ K => f.f i) (ρ_ K).inv_hom_id
  dsimp only at h
  rw [hi] at h
  apply (cancel_epi (ρ_ (K.X i)).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id] using h.symm

theorem complexRightUnitor_apply_zero (K : Complex.{u,u} R) (i : ℤ) (x : K.X i) (r : R) :
    (ρ_ K).hom.f i (ιTensorObj K (𝟙_ (Complex.{u,u} R)) i 0 i (add_zero i)
      (x ⊗ₜ[R] ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv r))) = r • x := by
  have h := congrArg (fun f : K.X i ⊗ 𝟙_ (ModuleCat R) ⟶ K.X i => f (x ⊗ₜ[R] r))
    (complexRightUnitor_component_zero K i)
  simp only [ModuleCat.comp_apply] at h
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  dsimp only [LinearMap.id_apply] at h
  rw [ModuleCat.MonoidalCategory.rightUnitor_hom_apply] at h
  exact h

theorem moduleEnrichedHomEquiv_apply_zero {M N : LeftModule A} (f : M ⟶ N) (r : R) :
    (moduleEnrichedHomEquiv M N f).f 0
        ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv r) =
      r • (strictMapToModuleCocycle f).val := by
  apply Subtype.ext
  apply Cochain.ext₀
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change ((moduleTensorCurry ((InternalModule.rightTensorUnitIso M).hom ≫ f)).f 0
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv r)).val.v i i (add_zero i) m =
    (r • Cochain.ofHom f.hom).v i i (add_zero i) m
  rw [moduleTensorCurry_apply, zero_mul, Int.negOnePow_zero, one_smul]
  change f.hom.f i ((ρ_ M.X).hom.f i (ιTensorObj M.X (𝟙_ (Complex.{u,u} R)) i 0 i (add_zero i)
      (m ⊗ₜ[R] ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv r)))) =
    (r • Cochain.ofHom f.hom).v i i (add_zero i) m
  rw [complexRightUnitor_apply_zero, Cochain.smul_v, Cochain.ofHom_v]
  change f.hom.f i (r • m) = r • f.hom.f i m
  exact (f.hom.f i).hom.map_smul r m

end DGAlgebra
