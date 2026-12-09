import MaoLuFiniteCells.FiniteCellProperty
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

namespace MaoLuKoszulRestricted
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite
open scoped ZeroObject
noncomputable section
universe u v u' v' w
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  (F : Cᵒᵖ ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]

def contravariantShiftIso (X : C) (n : ℤ) :
    F.obj (Opposite.op (X⟦n⟧)) ≅ (F.obj (Opposite.op X))⟦-n⟧ :=
  (F.mapIso ((shiftFunctorOpIso C (-n) n (neg_add_cancel n)).app (Opposite.op X))).symm ≪≫
    (F.commShiftIso (-n)).app (Opposite.op X)

def contravariantPreimage (P : ObjectProperty D) : ObjectProperty C :=
  fun X => P (F.obj (Opposite.op X))

instance contravariantPreimage_iso (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] :
    (contravariantPreimage F P).IsClosedUnderIsomorphisms where
  of_iso e hX := P.prop_of_iso (F.mapIso e.op).symm hX

instance contravariantPreimage_zero (P : ObjectProperty D)
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] :
    (contravariantPreimage F P).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, P.prop_of_isZero (F.map_isZero (isZero_zero C).op)⟩

instance contravariantPreimage_shift (P : ObjectProperty D)
    [P.IsClosedUnderIsomorphisms] [P.IsStableUnderShift ℤ] :
    (contravariantPreimage F P).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    intro X hX
    exact P.prop_of_iso (contravariantShiftIso F X n).symm (P.le_shift (-n) _ hX)⟩

instance contravariantPreimage_triangulated (P : ObjectProperty D)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] :
    (contravariantPreimage F P).IsTriangulated where
  ext₂' T hT hA hC := by
    apply (contravariantPreimage F P).le_isoClosure
    exact P.ext_of_isTriangulatedClosed₂
      (F.mapTriangle.obj ((triangleOpEquivalence C).functor.obj (Opposite.op T)))
      (F.map_distinguished _ (op_distinguished T hT)) hC hA

variable [HasCoproducts.{w} C] [HasCoproducts.{w} D]

theorem contravariant_finiteCell {G X : C} (hX : MaoLuFiniteCells.FiniteCell G X) :
    MaoLuFiniteCells.FiniteCell (F.obj (Opposite.op G)) (F.obj (Opposite.op X)) :=
  hX (contravariantPreimage F (MaoLuFiniteCells.FiniteCell (F.obj (Opposite.op G))))
    inferInstance inferInstance (MaoLuFiniteCells.finiteCell_generator _)

theorem contravariant_retract {X Y : C} (j : X ⟶ Y) (r : Y ⟶ X) (h : j ≫ r = 𝟙 X) :
    F.map r.op ≫ F.map j.op = 𝟙 (F.obj (Opposite.op X)) := by
  rw [← F.map_comp, ← op_comp, h, op_id, F.map_id]

end
end MaoLuKoszulRestricted
