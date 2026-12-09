import MaoLuKoszulRestricted.PaperRestricted
import MaoLuKoszulRestricted.IntersectionProperty

namespace MaoLuKoszulRestricted
open CategoryTheory DGAlgebra MaoLuKoszulFunctors MaoLuKoszulPerfect
open MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules MaoLuInvariants
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
variable (k : Type) [Field k]

instance koszulResidueCells1_isoClosed : (koszulResidueCells1 k).IsClosedUnderIsomorphisms := by
  unfold koszulResidueCells1
  infer_instance

/-- An intrinsic characterization using the actual reverse Hom and canonical counit. -/
theorem koszulResidueCells1_iff (Y : Derived (constantAlgebra (R := k) (Truncated k 3))) :
    koszulResidueCells1 k Y ↔
      MaoLuCompact.IsCompact.{1,1,0} ((koszulReverseHomFunctor1 k).obj (Opposite.op Y)) ∧ paperCounitProperty1 k Y := by
  constructor
  · intro hY
    exact ⟨koszulResidueCells_reverse_compact1 k Y hY,paperCounit1_retractCells k Y hY⟩
  · rintro ⟨hG,hε⟩
    letI : IsIso ((MaoLuKoszulAdjunction.koszulDerivedHomAdjunction1 k).counit.app (Opposite.op Y)) := hε
    exact (koszulResidueCells1 k).prop_of_iso
      ((asIso ((MaoLuKoszulAdjunction.koszulDerivedHomAdjunction1 k).counit.app (Opposite.op Y))).unop.symm)
      (koszulCompact_image1 k ((koszulReverseHomFunctor1 k).obj (Opposite.op Y)) hG)

instance koszulResidueCells1_triangulated : (koszulResidueCells1 k).IsTriangulated := by
  have he : koszulResidueCells1 k = propertyIntersection
      (contravariantPreimage (koszulReverseHomFunctor1 k) (MaoLuFiniteCells.compactProperty (C := Derived (dgAlgebra (data1 k)))))
      (paperCounitProperty1 k) :=
    funext (fun Y => propext (koszulResidueCells1_iff k Y))
  rw [he]
  infer_instance

theorem koszulResidueCells1_retract (X Y : Derived (constantAlgebra (R := k) (Truncated k 3)))
    (hY : koszulResidueCells1 k Y) (j : X ⟶ Y) (r : Y ⟶ X) (hjr : j ≫ r = 𝟙 X) :
    koszulResidueCells1 k X := retractCells_retract hY j r hjr

instance koszulResidueCells2_isoClosed : (koszulResidueCells2 k).IsClosedUnderIsomorphisms := by
  unfold koszulResidueCells2
  infer_instance

/-- An intrinsic characterization using the actual reverse Hom and canonical counit. -/
theorem koszulResidueCells2_iff (Y : Derived (constantAlgebra (R := k) (Truncated k 4))) :
    koszulResidueCells2 k Y ↔
      MaoLuCompact.IsCompact.{1,1,0} ((koszulReverseHomFunctor2 k).obj (Opposite.op Y)) ∧ paperCounitProperty2 k Y := by
  constructor
  · intro hY
    exact ⟨koszulResidueCells_reverse_compact2 k Y hY,paperCounit2_retractCells k Y hY⟩
  · rintro ⟨hG,hε⟩
    letI : IsIso ((MaoLuKoszulAdjunction.koszulDerivedHomAdjunction2 k).counit.app (Opposite.op Y)) := hε
    exact (koszulResidueCells2 k).prop_of_iso
      ((asIso ((MaoLuKoszulAdjunction.koszulDerivedHomAdjunction2 k).counit.app (Opposite.op Y))).unop.symm)
      (koszulCompact_image2 k ((koszulReverseHomFunctor2 k).obj (Opposite.op Y)) hG)

instance koszulResidueCells2_triangulated : (koszulResidueCells2 k).IsTriangulated := by
  have he : koszulResidueCells2 k = propertyIntersection
      (contravariantPreimage (koszulReverseHomFunctor2 k) (MaoLuFiniteCells.compactProperty (C := Derived (dgAlgebra (data2 k)))))
      (paperCounitProperty2 k) :=
    funext (fun Y => propext (koszulResidueCells2_iff k Y))
  rw [he]
  infer_instance

theorem koszulResidueCells2_retract (X Y : Derived (constantAlgebra (R := k) (Truncated k 4)))
    (hY : koszulResidueCells2 k Y) (j : X ⟶ Y) (r : Y ⟶ X) (hjr : j ≫ r = 𝟙 X) :
    koszulResidueCells2 k X := retractCells_retract hY j r hjr

end
end MaoLuKoszulRestricted
