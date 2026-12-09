import MaoLuKoszulExact.ReuseOppositeCoordinates
import Mathlib.CategoryTheory.Triangulated.Opposite.Triangle

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
namespace MaoLuKoszulExact
variable {C : Type*} [Category C] [HasShift C ℤ]

theorem opShiftCounit_inv_app_unop (X : C) (n : ℤ) :
    ((opShiftFunctorEquivalence C n).counitIso.inv.app (Opposite.op X)).unop =
      (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).hom.app X := by
  change ((shiftFunctorOpIso C n (-n) (add_neg_cancel n)).inv.app
      (Opposite.op ((shiftFunctor C n).obj X))).unop ≫
        (shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).hom.app X = _
  rw [shiftFunctorOpNegIso_inv_app]
  exact Category.id_comp _

theorem triangleOp_mor3_unop (T : Triangle C) :
    (((triangleOpEquivalence C).functor.obj (Opposite.op T)).mor₃).unop =
      T.mor₃⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId C 1 (-1) (add_neg_cancel 1)).hom.app T.obj₁ := by
  change ((shiftFunctor Cᵒᵖ (1 : ℤ)).map T.mor₃.op).unop ≫
    ((opShiftFunctorEquivalence C 1).counitIso.inv.app (Opposite.op T.obj₁)).unop = _
  rw [opShiftCounit_inv_app_unop]
  rfl

end MaoLuKoszulExact
