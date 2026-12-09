import Mathlib.CategoryTheory.Triangulated.Opposite.Basic
import Mathlib.CategoryTheory.Shift.CommShift

namespace MaoLuKoszulExact
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]

theorem oppositeCommShift_isoZero_inv_app (F : Cᵒᵖ ⥤ D) (X : C) :
    (Functor.CommShift.isoZero F ℤ).inv.app (Opposite.op X) =
      (shiftFunctorZero D ℤ).hom.app (F.obj (Opposite.op X)) ≫
        F.map (((shiftFunctorZero C ℤ).hom.app X).op) := by
  simp [Functor.CommShift.isoZero_inv_app,shiftFunctorZero_op_inv_app,shiftFunctorOpIso]
  erw [F.map_id,Category.comp_id]

theorem oppositeCommShift_isoAdd_inv_app (F : Cᵒᵖ ⥤ D) (a b : ℤ)
    (ea : shiftFunctor Cᵒᵖ a ⋙ F ≅ F ⋙ shiftFunctor D a)
    (eb : shiftFunctor Cᵒᵖ b ⋙ F ≅ F ⋙ shiftFunctor D b) (X : C) :
    (Functor.CommShift.isoAdd ea eb).inv.app (Opposite.op X) =
      (shiftFunctorAdd D a b).hom.app (F.obj (Opposite.op X)) ≫
        (shiftFunctor D b).map (ea.inv.app (Opposite.op X)) ≫
        eb.inv.app (Opposite.op ((shiftFunctor C (-a)).obj X)) ≫
        F.map (((shiftFunctorAdd' C (-a) (-b) (-(a+b)) (by omega)).hom.app X).op) := by
  have hs := shiftFunctorAdd'_op_inv_app (Opposite.op X) a b (a+b) rfl
    (-a) (-b) (-(a+b)) (add_neg_cancel a) (add_neg_cancel b) (add_neg_cancel (a+b))
  rw [shiftFunctorAdd'_eq_shiftFunctorAdd] at hs
  rw [Functor.CommShift.isoAdd_inv_app,hs]
  simp [shiftFunctorOpIso]
  erw [F.map_id,Category.comp_id]
  rfl

end
end MaoLuKoszulExact



