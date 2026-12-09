import MaoLuKoszulEvaluation.Support.BimoduleTensorRightActionComponents
import MaoLuKoszulEvaluation.Support.BimoduleRightLinearityComponents

/-! Right-linearity out of a balanced tensor is detected on its actual homogeneous generators. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem complexWhiskerRight_apply {K L : Complex.{u,u} R} (f : K ⟶ L) (S : Complex.{u,u} R)
    (i j q : ℤ) (h : i + j = q) (x : K.X i) (s : S.X j) :
    (f ▷ S).f q (ιTensorObj K S i j q h (x ⊗ₜ[R] s)) =
      ιTensorObj L S i j q h (f.f i x ⊗ₜ[R] s) := by
  rw [← tensorHom_id, complexTensorMap_apply]
  rfl

theorem bimoduleTensor_rightLinear_iff_components (P : Bimod B A) (N : Bimod A C)
    (M : Bimod B C) (f : (P.tensorBimod N).X ⟶ M.X) :
    (P.tensorBimod N).actRight ≫ f = (f ▷ C.X) ≫ M.actRight ↔
      ∀ (i j k q : ℤ) (h : i + j + k = q) (x : P.X.X i) (n : N.X.X j) (c : C.X.X k),
        f.f q ((bimoduleTensorπ P (InternalBimodule.toLeftModule N)).f q
          (ιTensorObj P.X N.X i (j + k) q (by omega)
            (x ⊗ₜ[R] N.actRight.f (j + k)
              (ιTensorObj N.X C.X j k (j + k) rfl (n ⊗ₜ[R] c))))) =
          M.actRight.f q (ιTensorObj M.X C.X (i + j) k q h
            (f.f (i + j) ((bimoduleTensorπ P (InternalBimodule.toLeftModule N)).f (i + j)
              (ιTensorObj P.X N.X i j (i + j) rfl (x ⊗ₜ[R] n))) ⊗ₜ[R] c)) := by
  constructor
  · intro hf i j k q h x n c
    have hh := (bimoduleRightLinear_iff_components f).1 hf (i + j) k q h
      ((bimoduleTensorπ P (InternalBimodule.toLeftModule N)).f (i + j)
        (ιTensorObj P.X N.X i j (i + j) rfl (x ⊗ₜ[R] n))) c
    rw [bimoduleTensor_actRight_apply_π P N i j k (i + j) q rfl h] at hh
    exact hh
  · intro hf
    let π := bimoduleTensorπ P (InternalBimodule.toLeftModule N)
    letI : Epi ((tensorRight C.X).map π) := by
      dsimp only [π]
      unfold bimoduleTensorπ
      infer_instance
    apply (cancel_epi ((tensorRight C.X).map π)).1
    apply HomologicalComplex.Hom.ext
    funext q
    apply complexTensorTripleLeft_hom_ext P.X N.X C.X q
    intro i j k h
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro x n c
    change f.f q ((P.tensorBimod N).actRight.f q
        ((π ▷ C.X).f q (ιTensorObj (P.X ⊗ N.X) C.X (i + j) k q h
          (ιTensorObj P.X N.X i j (i + j) rfl (x ⊗ₜ[R] n) ⊗ₜ[R] c)))) =
      M.actRight.f q ((f ▷ C.X).f q
        ((π ▷ C.X).f q (ιTensorObj (P.X ⊗ N.X) C.X (i + j) k q h
          (ιTensorObj P.X N.X i j (i + j) rfl (x ⊗ₜ[R] n) ⊗ₜ[R] c))))
    erw [complexWhiskerRight_apply π C.X (i + j) k q h
      (ιTensorObj P.X N.X i j (i + j) rfl (x ⊗ₜ[R] n)) c,
      complexWhiskerRight_apply f C.X (i + j) k q h
        (π.f (i + j) (ιTensorObj P.X N.X i j (i + j) rfl (x ⊗ₜ[R] n))) c]
    dsimp only [π]
    erw [bimoduleTensor_actRight_apply_π P N i j k (i + j) q rfl h x n c]
    exact hf i j k q h x n c

end DGAlgebra
