import MaoLuKoszulGenerators.ResiduePerfect
import MaoLuKoszulRestricted.IntersectionProperty

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra MaoLuKoszulFunctors MaoLuKoszulAdjunction MaoLuKoszulPerfect
open MaoLuKoszulRestricted MaoLuDG MaoLuExt MaoLuKoszulDual
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
variable (k : Type) [Field k]

instance originalResidueCells1_isoClosed : (originalResidueCells1 k).IsClosedUnderIsomorphisms := by
  unfold originalResidueCells1
  infer_instance

theorem originalResidueCells1_iff (X : Derived (dgAlgebra (data1 k))) :
    originalResidueCells1 k X ↔
      MaoLuCompact.IsCompact.{1,1,0} ((koszulHomFunctor1 k).obj (Opposite.op X)) ∧ IsIso ((koszulDerivedHomAdjunction1 k).unit.app X) := by
  constructor
  · intro hX
    exact ⟨koszulOriginalCells_image_compact1 k X hX,koszulCanonicalUnitCells1_isIso k X hX⟩
  · rintro ⟨hF,hη⟩
    letI := hη
    exact (originalResidueCells1 k).prop_of_iso (asIso ((koszulDerivedHomAdjunction1 k).unit.app X)).symm
      (koszulExtCompact_reverse_cells1 k ((koszulHomFunctor1 k).obj (Opposite.op X)) hF)

instance originalResidueCells1_triangulated : (originalResidueCells1 k).IsTriangulated := by
  have he : originalResidueCells1 k = propertyIntersection
      (contravariantPreimage (koszulHomFunctor1 k) (MaoLuFiniteCells.compactProperty (C := Derived (constantAlgebra (R := k) (Truncated k 3)))))
      (componentIsoProperty (koszulDerivedHomAdjunction1 k).unit) :=
    funext (fun X => propext (originalResidueCells1_iff k X))
  rw [he]
  infer_instance

theorem originalResidueCells1_generator : originalResidueCells1 k ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) := retractCells_generator _

theorem originalResidueCells1_retract (X Y : Derived (dgAlgebra (data1 k))) (hY : originalResidueCells1 k Y)
    (j : X ⟶ Y) (r : Y ⟶ X) (hjr : j ≫ r = 𝟙 X) : originalResidueCells1 k X :=
  retractCells_retract hY j r hjr

theorem originalResidueCells1_minimal (P : ObjectProperty (Derived (dgAlgebra (data1 k))))
    (hPi : P.IsClosedUnderIsomorphisms) (hPt : P.IsTriangulated) (hPr : RetractClosed P)
    (hG : P ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))) : originalResidueCells1 k ≤ P := retractCells_minimal _ P hPi hPt hPr hG

instance originalResidueCells2_isoClosed : (originalResidueCells2 k).IsClosedUnderIsomorphisms := by
  unfold originalResidueCells2
  infer_instance

theorem originalResidueCells2_iff (X : Derived (dgAlgebra (data2 k))) :
    originalResidueCells2 k X ↔
      MaoLuCompact.IsCompact.{1,1,0} ((koszulHomFunctor2 k).obj (Opposite.op X)) ∧ IsIso ((koszulDerivedHomAdjunction2 k).unit.app X) := by
  constructor
  · intro hX
    exact ⟨koszulOriginalCells_image_compact2 k X hX,koszulCanonicalUnitCells2_isIso k X hX⟩
  · rintro ⟨hF,hη⟩
    letI := hη
    exact (originalResidueCells2 k).prop_of_iso (asIso ((koszulDerivedHomAdjunction2 k).unit.app X)).symm
      (koszulExtCompact_reverse_cells2 k ((koszulHomFunctor2 k).obj (Opposite.op X)) hF)

instance originalResidueCells2_triangulated : (originalResidueCells2 k).IsTriangulated := by
  have he : originalResidueCells2 k = propertyIntersection
      (contravariantPreimage (koszulHomFunctor2 k) (MaoLuFiniteCells.compactProperty (C := Derived (constantAlgebra (R := k) (Truncated k 4)))))
      (componentIsoProperty (koszulDerivedHomAdjunction2 k).unit) :=
    funext (fun X => propext (originalResidueCells2_iff k X))
  rw [he]
  infer_instance

theorem originalResidueCells2_generator : originalResidueCells2 k ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) := retractCells_generator _

theorem originalResidueCells2_retract (X Y : Derived (dgAlgebra (data2 k))) (hY : originalResidueCells2 k Y)
    (j : X ⟶ Y) (r : Y ⟶ X) (hjr : j ≫ r = 𝟙 X) : originalResidueCells2 k X :=
  retractCells_retract hY j r hjr

theorem originalResidueCells2_minimal (P : ObjectProperty (Derived (dgAlgebra (data2 k))))
    (hPi : P.IsClosedUnderIsomorphisms) (hPt : P.IsTriangulated) (hPr : RetractClosed P)
    (hG : P ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))) : originalResidueCells2 k ≤ P := retractCells_minimal _ P hPi hPt hPr hG

end
end MaoLuKoszulGenerators
