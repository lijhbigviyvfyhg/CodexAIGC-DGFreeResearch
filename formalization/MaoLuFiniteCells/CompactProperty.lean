import MaoLuFiniteCells.CompactTriangles
import Mathlib.CategoryTheory.Triangulated.Subcategory

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

def compactProperty : ObjectProperty C := MaoLuCompact.IsCompact.{u,v,w}

instance compactProperty_iso : (compactProperty (C := C)).IsClosedUnderIsomorphisms where
  of_iso e hX := MaoLuCompact.isCompact_of_iso e hX

theorem compact_zero : MaoLuCompact.IsCompact.{u,v,w} (0 : C) := by
  intro I Y f
  have hf : f=0 := (isZero_zero C).eq_of_src f 0
  rw [hf]
  exact finiteCoproductMap_zero Y 0

theorem compact_triangle_middle (T : Triangle C) (hT : T∈distTriang C)
    (hA : MaoLuCompact.IsCompact.{u,v,w} T.obj₁)
    (hC : MaoLuCompact.IsCompact.{u,v,w} T.obj₃) :
    MaoLuCompact.IsCompact.{u,v,w} T.obj₂ :=
  compact_triangle_third T.invRotate (inv_rot_of_distTriang T hT) (compact_shift hC (-1 : ℤ)) hA

instance compactProperty_zero : (compactProperty (C := C)).ContainsZero where
  exists_zero := ⟨0,isZero_zero C,compact_zero⟩

instance compactProperty_shift : (compactProperty (C := C)).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hX => compact_shift hX n⟩

instance compactProperty_triangulated : (compactProperty (C := C)).IsTriangulated where
  ext₂' T hT hA hC := (compactProperty (C := C)).le_isoClosure _ (compact_triangle_middle T hT hA hC)

end
end MaoLuFiniteCells
