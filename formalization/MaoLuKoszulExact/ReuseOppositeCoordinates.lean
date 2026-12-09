import Mathlib.CategoryTheory.Triangulated.Opposite.Basic

/-! Explicit shift coherence maps in the opposite category. -/

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
namespace MaoLuKoszulExact
variable {C : Type*} [Category C] [HasShift C ℤ]

theorem shiftFunctorOpNegIso_hom_app (n : ℤ) (X : Cᵒᵖ) :
    (shiftFunctorOpIso C n (-n) (add_neg_cancel n)).hom.app X = 𝟙 _ := rfl

theorem shiftFunctorOpNegIso_inv_app (n : ℤ) (X : Cᵒᵖ) :
    (shiftFunctorOpIso C n (-n) (add_neg_cancel n)).inv.app X = 𝟙 _ := rfl

theorem shiftFunctorZero_op_inv_app_direct (X : Cᵒᵖ) :
    (shiftFunctorZero Cᵒᵖ ℤ).inv.app X = ((shiftFunctorZero C ℤ).hom.app X.unop).op := by
  rw [shiftFunctorZero_op_inv_app]
  have hi : (shiftFunctorOpIso C 0 0 (zero_add 0)).inv.app X = 𝟙 _ := rfl
  rw [hi]
  change ((shiftFunctorZero C ℤ).hom.app X.unop).op ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem shiftFunctorAdd_op_inv_app_direct (a b : ℤ) (X : Cᵒᵖ) :
    (shiftFunctorAdd Cᵒᵖ a b).inv.app X =
      ((shiftFunctorAdd' C (-a) (-b) (-(a + b)) (by omega)).hom.app X.unop).op := by
  rw [← shiftFunctorAdd'_eq_shiftFunctorAdd]
  rw [shiftFunctorAdd'_op_inv_app X a b (a + b) rfl
    (-a) (-b) (-(a + b)) (add_neg_cancel a) (add_neg_cancel b) (add_neg_cancel (a + b))]
  simp only [shiftFunctorOpNegIso_hom_app, shiftFunctorOpNegIso_inv_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  change ((shiftFunctorAdd' C (-a) (-b) (-(a + b)) (by omega)).hom.app X.unop).op ≫ 𝟙 _ = _
  rw [Category.comp_id]

end MaoLuKoszulExact
