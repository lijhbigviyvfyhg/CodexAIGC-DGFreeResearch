import MaoLuKoszulEvaluation.Support.BimoduleHomRightActionComponents
import MaoLuDGSupport.ComplexTensorTripleExt
import MaoLuBimoduleBidual.Support.ComplexTensorMapComponents

/-! The native balanced tensor projection retains the actual homogeneous outer right action. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem bimoduleTensor_actRight_apply_π (P : Bimod B A) (N : Bimod A C)
    (i j k p q : ℤ) (hij : i + j = p) (hpq : p + k = q)
    (x : P.X.X i) (n : N.X.X j) (c : C.X.X k) :
    (P.tensorBimod N).actRight.f q
        (ιTensorObj (P.tensorBimod N).X C.X p k q hpq
          ((bimoduleTensorπ P (InternalBimodule.toLeftModule N)).f p
            (ιTensorObj P.X N.X i j p hij (x ⊗ₜ[R] n)) ⊗ₜ[R] c)) =
      (bimoduleTensorπ P (InternalBimodule.toLeftModule N)).f q
        (ιTensorObj P.X N.X i (j + k) q (by omega)
          (x ⊗ₜ[R] N.actRight.f (j + k)
            (ιTensorObj N.X C.X j k (j + k) rfl (n ⊗ₜ[R] c)))) := by
  have h := congrArg (fun t : (P.X ⊗ N.X) ⊗ C.X ⟶ (P.tensorBimod N).X =>
      (ιTensorObj P.X N.X i j p hij ▷ C.X.X k) ≫
        ιTensorObj (P.X ⊗ N.X) C.X p k q hpq ≫ t.f q)
    (Bimod.TensorBimod.π_tensor_id_actRight P N)
  simp only [HomologicalComplex.comp_f] at h
  erw [ιTensorObj_whiskerRight_f_assoc (bimoduleTensorπ P (InternalBimodule.toLeftModule N)) C.X p k q hpq,
    ← comp_whiskerRight_assoc] at h
  rw [ιTensorObj_associator_hom'_assoc P.X N.X C.X
      i j k p (j + k) q hij rfl hpq] at h
  erw [ιTensorObj_whiskerLeft_f_assoc P.X N.actRight i (j + k) q (by omega)] at h
  have he := congrArg (fun t : (P.X.X i ⊗ N.X.X j) ⊗ C.X.X k ⟶ (P.tensorBimod N).X.X q =>
      t ((x ⊗ₜ[R] n) ⊗ₜ[R] c)) h
  simp only [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] at he
  erw [ModuleCat.MonoidalCategory.whiskerLeft_apply] at he
  dsimp only [LinearMap.id_apply] at he
  exact he

end DGAlgebra
