import MaoLuKoszulRestricted.PaperThickClosure

namespace MaoLuKoszulRestricted
open CategoryTheory DGAlgebra MaoLuKoszulFunctors MaoLuKoszulDual MaoLuKoszulBimodules
open MaoLuDG MaoLuExt MaoLuInvariants
noncomputable section
variable {C : Type*} [Category C] [Preadditive C] [CategoryTheory.Limits.HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

def RetractClosed (P : ObjectProperty C) : Prop :=
  ∀ (X Y : C) (j : X ⟶ Y) (r : Y ⟶ X), j ≫ r = 𝟙 X → P Y → P X

theorem retractCells_minimal (G : C) (P : ObjectProperty C)
    (hPi : P.IsClosedUnderIsomorphisms) (hPt : P.IsTriangulated)
    (hPr : RetractClosed P) (hG : P G) : retractCells G ≤ P := by
  rintro X ⟨Y,hY,j,r,hjr⟩
  exact hPr X Y j r hjr (hY P hPi hPt hG)

variable (k : Type) [Field k]

theorem koszulResidueCells1_generator : koszulResidueCells1 k
    ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj (residueDGModule constant3)) :=
  retractCells_generator _

theorem koszulResidueCells2_generator : koszulResidueCells2 k
    ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj (residueDGModule constant4)) :=
  retractCells_generator _

theorem koszulResidueCells1_minimal
    (P : ObjectProperty (Derived (constantAlgebra (R := k) (Truncated k 3))))
    (hPi : P.IsClosedUnderIsomorphisms) (hPt : P.IsTriangulated) (hPr : RetractClosed P)
    (hG : P ((toDerived (constantAlgebra (R := k) (Truncated k 3))).obj (residueDGModule constant3))) :
    koszulResidueCells1 k ≤ P := retractCells_minimal _ P hPi hPt hPr hG

theorem koszulResidueCells2_minimal
    (P : ObjectProperty (Derived (constantAlgebra (R := k) (Truncated k 4))))
    (hPi : P.IsClosedUnderIsomorphisms) (hPt : P.IsTriangulated) (hPr : RetractClosed P)
    (hG : P ((toDerived (constantAlgebra (R := k) (Truncated k 4))).obj (residueDGModule constant4))) :
    koszulResidueCells2 k ≤ P := retractCells_minimal _ P hPi hPt hPr hG

end
end MaoLuKoszulRestricted
