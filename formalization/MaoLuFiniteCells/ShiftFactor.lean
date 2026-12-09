import MaoLuFiniteCells.FiniteFactor

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
universe u v w
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem compactFactor_shift (P : ObjectProperty C) [P.IsStableUnderShift ℤ]
    {Y : C} (hY : CompactFactor.{u,v,w} P Y) (n : ℤ) :
    CompactFactor.{u,v,w} P (Y⟦n⟧) := by
  intro X hX f
  let E := shiftEquiv C n
  let adj := E.symm.toAdjunction
  have hXi : MaoLuCompact.IsCompact.{u,v,w} (E.inverse.obj X) := compact_shift hX (-n)
  let f' := (adj.homEquiv X Y).symm f
  obtain ⟨F,hF,a,b,hab⟩ := hY _ hXi f'
  refine ⟨E.functor.obj F,P.le_shift n _ hF,adj.homEquiv X F a,E.functor.map b,?_⟩
  calc
    _ = adj.homEquiv X Y (a≫b) := (adj.homEquiv_naturality_right a b).symm
    _ = f := by rw [hab]; exact (adj.homEquiv X Y).apply_symm_apply f

end
end MaoLuFiniteCells
