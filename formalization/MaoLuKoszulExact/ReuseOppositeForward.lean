import MaoLuKoszulExact.ReuseOppositeCoordinates

/-! Forward shift coherence maps in the actual opposite-category shift convention. -/

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
namespace MaoLuKoszulExact
variable {C : Type*} [Category C] [HasShift C ℤ]

theorem shiftFunctorZero_op_hom_app_direct (X : Cᵒᵖ) :
    (shiftFunctorZero Cᵒᵖ ℤ).hom.app X = ((shiftFunctorZero C ℤ).inv.app X.unop).op := by
  apply (cancel_mono ((shiftFunctorZero Cᵒᵖ ℤ).inv.app X)).1
  rw [Iso.hom_inv_id_app, shiftFunctorZero_op_inv_app_direct]
  apply Quiver.Hom.unop_inj
  change 𝟙 _ = (shiftFunctorZero C ℤ).hom.app X.unop ≫ (shiftFunctorZero C ℤ).inv.app X.unop
  exact (Iso.hom_inv_id_app _ _).symm

theorem shiftFunctorAdd_op_hom_app_direct (a b : ℤ) (X : Cᵒᵖ) :
    (shiftFunctorAdd Cᵒᵖ a b).hom.app X =
      ((shiftFunctorAdd' C (-a) (-b) (-(a + b)) (by omega)).inv.app X.unop).op := by
  apply (cancel_mono ((shiftFunctorAdd Cᵒᵖ a b).inv.app X)).1
  rw [Iso.hom_inv_id_app, shiftFunctorAdd_op_inv_app_direct]
  apply Quiver.Hom.unop_inj
  change 𝟙 _ = (shiftFunctorAdd' C (-a) (-b) (-(a + b)) (by omega)).hom.app X.unop ≫
    (shiftFunctorAdd' C (-a) (-b) (-(a + b)) (by omega)).inv.app X.unop
  exact (Iso.hom_inv_id_app _ _).symm

end MaoLuKoszulExact
