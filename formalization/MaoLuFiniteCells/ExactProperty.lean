import MaoLuFiniteCells.FiniteCellProperty

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
universe u v u' v' w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasCoproducts.{w} D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

def exactInverseImage_triangulated (F : C⥤D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty D) [P.IsClosedUnderIsomorphisms] [P.IsTriangulated] :
    (P.inverseImage F).IsTriangulated where
  exists_zero := ⟨0,isZero_zero C,P.prop_of_isZero (F.map_isZero (isZero_zero C))⟩
  isStableUnderShiftBy n := ⟨by
    intro X hX
    exact P.prop_of_iso (((F.commShiftIso n).app X).symm) (P.le_shift n _ hX)⟩
  ext₂' T hT hA hC := (P.inverseImage F).le_isoClosure _
    (P.ext_of_isTriangulatedClosed₂ (F.mapTriangle.obj T) (F.map_distinguished T hT) hA hC)

theorem finiteCell_map (F : C⥤D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]
    {G X : C} (hX : FiniteCell G X) : FiniteCell (F.obj G) (F.obj X) := by
  intro P hPi hPt hG
  letI := hPi
  letI := hPt
  letI := exactInverseImage_triangulated F P
  exact hX (P.inverseImage F) inferInstance inferInstance hG

theorem finiteCell_change_generator {G H X : C} (e : G≅H) (hX : FiniteCell G X) :
    FiniteCell H X := by
  intro P hPi hPt hH
  letI := hPi
  letI := hPt
  exact hX P hPi hPt (P.prop_of_iso e.symm hH)

end
end MaoLuFiniteCells
