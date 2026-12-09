import MaoLuKoszulRestricted.RetractCells
import MaoLuKoszulRestricted.ContravariantCells

namespace MaoLuKoszulRestricted
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u v u' v' w
variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  (F : Cᵒᵖ ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated]

theorem contravariant_retractCells {G X : C} (hX : retractCells G X) :
    retractCells (F.obj (Opposite.op G)) (F.obj (Opposite.op X)) := by
  obtain ⟨Y,hY,j,r,hjr⟩ := hX
  exact ⟨F.obj (Opposite.op Y),contravariant_finiteCell F hY,
    F.map r.op,F.map j.op,contravariant_retract F j r hjr⟩

omit [HasCoproducts.{w} D] in
theorem compact_image_retractCells {R : Type} [CommRing R] (A : DGAlgebra.Algebra R)
    (H : (DGAlgebra.Derived A)ᵒᵖ ⥤ D) [H.Additive] [H.CommShift ℤ] [H.IsTriangulated]
    (X : DGAlgebra.Derived A) (hX : MaoLuCompact.IsCompact.{1,1,0} X)
    [HasCoproducts.{0} D] :
    retractCells (H.obj (Opposite.op ((DGAlgebra.toDerived A).obj (DGAlgebra.regularModule A))))
      (H.obj (Opposite.op X)) := by
  exact contravariant_retractCells H
    (MaoLuFiniteCells.every_compact_DG_finiteCell_retract A X hX)

end
end MaoLuKoszulRestricted
