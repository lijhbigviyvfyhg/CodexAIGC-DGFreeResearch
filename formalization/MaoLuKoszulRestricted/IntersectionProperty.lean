import Mathlib.CategoryTheory.Triangulated.Subcategory

namespace MaoLuKoszulRestricted
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

def propertyIntersection (P Q : ObjectProperty C) : ObjectProperty C := fun X => P X ∧ Q X

instance propertyIntersection_isoClosed (P Q : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms] :
    (propertyIntersection P Q).IsClosedUnderIsomorphisms where
  of_iso e hX := ⟨P.prop_of_iso e hX.1,Q.prop_of_iso e hX.2⟩

instance propertyIntersection_zero (P Q : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms] [P.ContainsZero] [Q.ContainsZero] :
    (propertyIntersection P Q).ContainsZero where
  exists_zero := ⟨0,isZero_zero C,P.prop_zero,Q.prop_zero⟩

instance propertyIntersection_shift (P Q : ObjectProperty C)
    [P.IsStableUnderShift ℤ] [Q.IsStableUnderShift ℤ] :
    (propertyIntersection P Q).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX => ⟨P.le_shift n X hX.1,Q.le_shift n X hX.2⟩⟩

instance propertyIntersection_triangulated (P Q : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms] [P.IsTriangulated] [Q.IsTriangulated] :
    (propertyIntersection P Q).IsTriangulated where
  ext₂' T hT hA hC := (propertyIntersection P Q).le_isoClosure _
    ⟨P.ext_of_isTriangulatedClosed₂ T hT hA.1 hC.1,
      Q.ext_of_isTriangulatedClosed₂ T hT hA.2 hC.2⟩

end
end MaoLuKoszulRestricted
