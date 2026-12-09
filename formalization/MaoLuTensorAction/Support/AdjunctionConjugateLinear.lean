import MaoLuDGSupport.AdjunctionLinear
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Linear.FunctorCategory

universe u₁ u₂ v₁ v₂ w
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

theorem adjunctionConjugate_app (α : L₂ ⟶ L₁) (Y : D) :
    (conjugateEquiv adj₁ adj₂ α).app Y =
      adj₂.homEquiv (R₁.obj Y) Y (α.app (R₁.obj Y) ≫ adj₁.counit.app Y) := by
  apply (adj₂.homEquiv (R₁.obj Y) Y).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  exact conjugateEquiv_counit adj₁ adj₂ α Y

variable [Preadditive C] [Preadditive D] (R : Type w) [Ring R] [Linear R C] [Linear R D]
  [R₂.Additive] [R₂.Linear R]

def adjunctionConjugateLinearEquiv : (L₂ ⟶ L₁) ≃ₗ[R] (R₁ ⟶ R₂) :=
  { conjugateEquiv adj₁ adj₂ with
    map_add' := by
      intro α β
      apply NatTrans.ext
      funext Y
      change (conjugateEquiv adj₁ adj₂ (α + β)).app Y =
        (conjugateEquiv adj₁ adj₂ α).app Y + (conjugateEquiv adj₁ adj₂ β).app Y
      simp only [adjunctionConjugate_app, NatTrans.app_add, Preadditive.add_comp]
      exact (adjunctionHomLinearEquiv R adj₂ (R₁.obj Y) Y).map_add _ _
    map_smul' := by
      intro r α
      apply NatTrans.ext
      funext Y
      change (conjugateEquiv adj₁ adj₂ (r • α)).app Y = r • (conjugateEquiv adj₁ adj₂ α).app Y
      simp only [adjunctionConjugate_app, NatTrans.app_smul, Linear.smul_comp]
      exact (adjunctionHomLinearEquiv R adj₂ (R₁.obj Y) Y).map_smul _ _ }

end DGAlgebra
