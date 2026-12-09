import MaoLuTensorAction.Support.AdjunctionShiftUnique

universe u₁ u₂ v₁ v₂ w
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {Γ : Type w} [AddMonoid Γ] [HasShift C Γ] [HasShift D Γ]

theorem adjunctionConjugateEquiv_commShift {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
    (a : L₁ ⊣ R₁) (b : L₂ ⊣ R₂) (α : L₂ ⟶ L₁)
    [L₁.CommShift Γ] [L₂.CommShift Γ] [R₁.CommShift Γ] [R₂.CommShift Γ]
    [a.CommShift Γ] [b.CommShift Γ] [NatTrans.CommShift α Γ] :
    NatTrans.CommShift (conjugateEquiv a b α) Γ := by
  have h : conjugateEquiv a b α =
      R₁.rightUnitor.inv ≫ Functor.whiskerLeft R₁ b.unit ≫ (Functor.associator R₁ L₂ R₂).inv ≫
        Functor.whiskerRight (Functor.whiskerLeft R₁ α ≫ a.counit) R₂ ≫ R₂.leftUnitor.hom := by
    apply NatTrans.ext
    funext X
    simp [conjugateEquiv_apply_app]
  rw [h]
  infer_instance

end DGAlgebra
