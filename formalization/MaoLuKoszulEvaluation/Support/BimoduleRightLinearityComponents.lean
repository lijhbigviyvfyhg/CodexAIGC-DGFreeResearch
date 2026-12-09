import MaoLuBimoduleBidual.Support.BimoduleEnveloping
import MaoLuBimoduleBidual.Support.ComplexTensorMapComponents

/-! The actual outer right-linearity equation can be checked on homogeneous pure tensors. -/

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B C : Algebra R} {P Q : Bimod B C}

theorem bimoduleRightLinear_iff_components (f : P.X ⟶ Q.X) :
    P.actRight ≫ f = (f ▷ C.X) ≫ Q.actRight ↔
      ∀ (i j q : ℤ) (h : i + j = q) (p : P.X.X i) (c : C.X.X j),
        f.f q (P.actRight.f q (ιTensorObj P.X C.X i j q h (p ⊗ₜ[R] c))) =
          Q.actRight.f q (ιTensorObj Q.X C.X i j q h (f.f i p ⊗ₜ[R] c)) := by
  constructor
  · intro hf i j q h p c
    have hh := congrArg (fun t : P.X ⊗ C.X ⟶ Q.X =>
      t.f q (ιTensorObj P.X C.X i j q h (p ⊗ₜ[R] c))) hf
    change f.f q (P.actRight.f q (ιTensorObj P.X C.X i j q h (p ⊗ₜ[R] c))) =
      Q.actRight.f q ((f ▷ C.X).f q (ιTensorObj P.X C.X i j q h (p ⊗ₜ[R] c))) at hh
    rw [← tensorHom_id, complexTensorMap_apply] at hh
    exact hh
  · intro hf
    apply HomologicalComplex.Hom.ext
    funext q
    apply mapBifunctor.hom_ext (K₁ := P.X) (K₂ := C.X)
      (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
    intro i j h
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro p c
    change f.f q (P.actRight.f q (ιTensorObj P.X C.X i j q h (p ⊗ₜ[R] c))) =
      Q.actRight.f q ((f ▷ C.X).f q (ιTensorObj P.X C.X i j q h (p ⊗ₜ[R] c)))
    rw [← tensorHom_id, complexTensorMap_apply]
    exact hf i j q h p c

end DGAlgebra
