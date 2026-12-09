import MaoLuFiniteCells.FiniteFactor

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem factorsThrough_zero (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] (X Y : C) : FactorsThrough P (0 : X⟶Y) :=
  ⟨0,P.prop_zero,0,0,by simp⟩

theorem factorsThrough_sum (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] {I : Type w} {X Y : C} (s : Finset I) (f : I→(X⟶Y))
    (hf : ∀ i∈s, FactorsThrough P (f i)) : FactorsThrough P (∑ i∈s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using factorsThrough_zero P X Y
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact factorsThrough_add P (hf i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem compactFactor_coproduct (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] {I : Type w} (Y : I→C) (hY : ∀ i, P (Y i)) :
    CompactFactor.{u,v,w} P (∐ Y) := by
  intro X hX f
  obtain ⟨s,g,hg⟩ := hX I Y f
  rw [hg]
  apply factorsThrough_sum P
  intro i _
  exact ⟨Y i,hY i,g i,Sigma.ι Y i,rfl⟩

theorem compactFactor_cofan (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulated] {I : Type w} (Y : I→C) (c : Cofan Y) (hc : IsColimit c)
    (hY : ∀ i, P (Y i)) : CompactFactor.{u,v,w} P c.pt :=
  compactFactor_iso ((coproductIsCoproduct Y).coconePointUniqueUpToIso hc)
    (compactFactor_coproduct P Y hY)

end
end MaoLuFiniteCells
