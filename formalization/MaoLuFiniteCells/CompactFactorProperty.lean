import MaoLuFiniteCells.FiniteExtension
import MaoLuFiniteCells.ShiftFactor
import MaoLuFiniteCells.CoproductFactor

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

instance compactFactorProperty_iso (P : ObjectProperty C) :
    (CompactFactor.{u,v,w} P).IsClosedUnderIsomorphisms where
  of_iso e hY := compactFactor_iso e hY

instance compactFactorProperty_zero (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] : (CompactFactor.{u,v,w} P).ContainsZero where
  exists_zero := ⟨0,isZero_zero C,by
    intro X _ f
    have hf : f=0 := (isZero_zero C).eq_of_tgt f 0
    rw [hf]
    exact factorsThrough_zero P X 0⟩

instance compactFactorProperty_shift (P : ObjectProperty C) [P.IsStableUnderShift ℤ] :
    (CompactFactor.{u,v,w} P).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hY => compactFactor_shift P hY n⟩

def compactFactorProperty_triangulated (P : ObjectProperty C)
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulated]
    (hP : ∀ Z, P Z → MaoLuCompact.IsCompact.{u,v,w} Z) :
    (CompactFactor.{u,v,w} P).IsTriangulated where
  ext₂' T hT hA hC := (CompactFactor.{u,v,w} P).le_isoClosure _
    (compactFactor_triangle_middle P hP T hT hA (compactFactor_shift P hA 1) hC)

theorem compactFactor_coproduct_closed (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] {I : Type w} (Y : I→C)
    (hY : ∀ i, CompactFactor.{u,v,w} P (Y i)) : CompactFactor.{u,v,w} P (∐ Y) := by
  intro X hX f
  obtain ⟨s,g,hg⟩ := hX I Y f
  rw [hg]
  apply factorsThrough_sum P
  intro i _
  exact factorsThrough_postcomp (hY i X hX (g i)) (Sigma.ι Y i)

theorem compactFactor_cofan_closed (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] {I : Type w} (Y : I→C) (c : Cofan Y) (hc : IsColimit c)
    (hY : ∀ i, CompactFactor.{u,v,w} P (Y i)) : CompactFactor.{u,v,w} P c.pt :=
  compactFactor_iso ((coproductIsCoproduct Y).coconePointUniqueUpToIso hc)
    (compactFactor_coproduct_closed P Y hY)

end
end MaoLuFiniteCells
