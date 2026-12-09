import MaoLuFiniteCells.CompactProperty
import MaoLuFiniteCells.FiniteFactor

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The least strictly full triangulated subcategory containing G.
No closure under arbitrary coproducts or retracts is included. -/
def FiniteCell (G : C) : ObjectProperty C := fun X =>
  ∀ (P : ObjectProperty C), P.IsClosedUnderIsomorphisms → P.IsTriangulated → P G → P X

theorem finiteCell_generator (G : C) : FiniteCell G G := fun _ _ _ hG => hG

instance finiteCell_iso (G : C) : (FiniteCell G).IsClosedUnderIsomorphisms where
  of_iso e hX := by
    intro P hPi hPt hG
    letI := hPi
    letI := hPt
    exact P.prop_of_iso e (hX P hPi hPt hG)

instance finiteCell_zero (G : C) : (FiniteCell G).ContainsZero where
  exists_zero := ⟨0,isZero_zero C,by
    intro P hPi hPt _
    letI := hPi
    letI := hPt
    exact P.prop_zero⟩

instance finiteCell_shift (G : C) : (FiniteCell G).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    intro X hX P hPi hPt hG
    letI := hPi
    letI := hPt
    exact P.le_shift n _ (hX P hPi hPt hG)⟩

instance finiteCell_triangulated (G : C) : (FiniteCell G).IsTriangulated where
  ext₂' T hT hA hC := by
    apply (FiniteCell G).le_isoClosure
    intro P hPi hPt hG
    letI := hPi
    letI := hPt
    exact P.ext_of_isTriangulatedClosed₂ T hT (hA P hPi hPt hG) (hC P hPi hPt hG)

theorem finiteCell_compact {G X : C} (hG : MaoLuCompact.IsCompact.{u,v,w} G)
    (hX : FiniteCell G X) : MaoLuCompact.IsCompact.{u,v,w} X :=
  hX compactProperty inferInstance inferInstance hG

end
end MaoLuFiniteCells
