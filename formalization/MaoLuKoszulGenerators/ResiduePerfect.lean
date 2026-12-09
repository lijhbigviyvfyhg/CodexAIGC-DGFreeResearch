import MaoLuKoszulGenerators.PaperResidueUnits
import MaoLuKoszulRestricted.PaperFunctorComparison
import MaoLuKoszulRestricted.GeneratedMinimality
import MaoLuKoszulRestricted.CompactCharacterization

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra MaoLuKoszulFunctors MaoLuKoszulAdjunction MaoLuKoszulPerfect
open MaoLuKoszulRestricted MaoLuDG MaoLuExt MaoLuKoszulDual
open CategoryTheory.Pretriangulated.Opposite
noncomputable section
variable (k : Type) [Field k]

/-- The explicit finite-cell retract closure of the original augmented A1 residue module. -/
def originalResidueCells1 : ObjectProperty (Derived (dgAlgebra (data1 k))) := retractCells ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))

theorem koszulOriginalCells_image_compact1 (X : Derived (dgAlgebra (data1 k))) (hX : originalResidueCells1 k X) :
    MaoLuCompact.IsCompact.{1,1,0} ((koszulHomFunctor1 k).obj (Opposite.op X)) :=
  retractCells_compact (MaoLuTiltingAction.regularDerived_compact (constantAlgebra (R := k) (Truncated k 3)))
    (retractCells_change_generator (koszulHomResidueImage1 k)
      (contravariant_retractCells (koszulHomFunctor1 k) hX))

theorem koszulExtCompact_reverse_cells1 (Y : Derived (constantAlgebra (R := k) (Truncated k 3)))
    (hY : MaoLuCompact.IsCompact.{1,1,0} Y) :
    originalResidueCells1 k ((koszulReverseHomFunctor1 k).obj (Opposite.op Y)) :=
  retractCells_change_generator (koszulReverseRegularImage1 k)
    (compact_image_retractCells (constantAlgebra (R := k) (Truncated k 3)) (koszulReverseHomFunctor1 k) Y hY)

theorem koszulCanonicalUnitCells1_isIso (X : Derived (dgAlgebra (data1 k))) (hX : originalResidueCells1 k X) :
    IsIso ((koszulDerivedHomAdjunction1 k).unit.app X) :=
  componentIso_retractCells (koszulDerivedHomAdjunction1 k).unit (koszulCanonicalUnitResidue1_isIso k) inferInstance hX

theorem koszulCanonicalCounitCompact1_isIso (Y : Derived (constantAlgebra (R := k) (Truncated k 3)))
    (hY : MaoLuCompact.IsCompact.{1,1,0} Y) : IsIso ((koszulDerivedHomAdjunction1 k).counit.app (Opposite.op Y)) := by
  obtain ⟨Z,hZ,j,r,hjr⟩ := MaoLuFiniteCells.every_compact_DG_finiteCell_retract (constantAlgebra (R := k) (Truncated k 3)) Y hY
  have hZ' : IsIso ((koszulDerivedHomAdjunction1 k).counit.app (Opposite.op Z)) :=
    hZ (paperCounitProperty1 k) inferInstance inferInstance (koszulCanonicalCounitRegular1_isIso k)
  exact componentIso_of_retract (koszulDerivedHomAdjunction1 k).counit r.op j.op (by rw [← op_comp,hjr,op_id]) hZ'

def koszulResiduePerfectOppositeEquivalence1 :
    (originalResidueCells1 k).FullSubcategory ≌ (oppositeObjects (perfectObjects (constantAlgebra (R := k) (Truncated k 3)))).FullSubcategory :=
  restrictedAdjunctionEquivalence (koszulDerivedHomAdjunction1 k) (originalResidueCells1 k) (oppositeObjects (perfectObjects (constantAlgebra (R := k) (Truncated k 3))))
    (fun X hX => koszulOriginalCells_image_compact1 k X hX)
    (fun Y hY => koszulExtCompact_reverse_cells1 k Y.unop hY)
    (koszulCanonicalUnitCells1_isIso k)
    (fun Y hY => koszulCanonicalCounitCompact1_isIso k Y.unop hY)

/-- Actual thick(k_Ai)^op to Perf(Ei) duality. Identification with D_fd(Ai) is a separate theorem. -/
def koszulResiduePerfectEquivalence1 :
    ((originalResidueCells1 k).FullSubcategory)ᵒᵖ ≌ (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).FullSubcategory :=
  (((koszulResiduePerfectOppositeEquivalence1 k).trans
    (oppositeSubcategoryEquivalence (perfectObjects (constantAlgebra (R := k) (Truncated k 3))))).op).trans (opOpEquivalence _)

def koszulResiduePerfectFunctorComparison1 :
    (koszulResiduePerfectEquivalence1 k).functor ⋙ (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).ι ≅
      (originalResidueCells1 k).ι.op ⋙ koszulHomFunctor1 k := Iso.refl _

def koszulResiduePerfectInverseComparison1 :
    (koszulResiduePerfectEquivalence1 k).inverse ⋙ (originalResidueCells1 k).ι.op ≅
      (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).ι ⋙ (koszulReverseHomFunctor1 k).rightOp := Iso.refl _

/-- The explicit finite-cell retract closure of the original augmented A2 residue module. -/
def originalResidueCells2 : ObjectProperty (Derived (dgAlgebra (data2 k))) := retractCells ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))

theorem koszulOriginalCells_image_compact2 (X : Derived (dgAlgebra (data2 k))) (hX : originalResidueCells2 k X) :
    MaoLuCompact.IsCompact.{1,1,0} ((koszulHomFunctor2 k).obj (Opposite.op X)) :=
  retractCells_compact (MaoLuTiltingAction.regularDerived_compact (constantAlgebra (R := k) (Truncated k 4)))
    (retractCells_change_generator (koszulHomResidueImage2 k)
      (contravariant_retractCells (koszulHomFunctor2 k) hX))

theorem koszulExtCompact_reverse_cells2 (Y : Derived (constantAlgebra (R := k) (Truncated k 4)))
    (hY : MaoLuCompact.IsCompact.{1,1,0} Y) :
    originalResidueCells2 k ((koszulReverseHomFunctor2 k).obj (Opposite.op Y)) :=
  retractCells_change_generator (koszulReverseRegularImage2 k)
    (compact_image_retractCells (constantAlgebra (R := k) (Truncated k 4)) (koszulReverseHomFunctor2 k) Y hY)

theorem koszulCanonicalUnitCells2_isIso (X : Derived (dgAlgebra (data2 k))) (hX : originalResidueCells2 k X) :
    IsIso ((koszulDerivedHomAdjunction2 k).unit.app X) :=
  componentIso_retractCells (koszulDerivedHomAdjunction2 k).unit (koszulCanonicalUnitResidue2_isIso k) inferInstance hX

theorem koszulCanonicalCounitCompact2_isIso (Y : Derived (constantAlgebra (R := k) (Truncated k 4)))
    (hY : MaoLuCompact.IsCompact.{1,1,0} Y) : IsIso ((koszulDerivedHomAdjunction2 k).counit.app (Opposite.op Y)) := by
  obtain ⟨Z,hZ,j,r,hjr⟩ := MaoLuFiniteCells.every_compact_DG_finiteCell_retract (constantAlgebra (R := k) (Truncated k 4)) Y hY
  have hZ' : IsIso ((koszulDerivedHomAdjunction2 k).counit.app (Opposite.op Z)) :=
    hZ (paperCounitProperty2 k) inferInstance inferInstance (koszulCanonicalCounitRegular2_isIso k)
  exact componentIso_of_retract (koszulDerivedHomAdjunction2 k).counit r.op j.op (by rw [← op_comp,hjr,op_id]) hZ'

def koszulResiduePerfectOppositeEquivalence2 :
    (originalResidueCells2 k).FullSubcategory ≌ (oppositeObjects (perfectObjects (constantAlgebra (R := k) (Truncated k 4)))).FullSubcategory :=
  restrictedAdjunctionEquivalence (koszulDerivedHomAdjunction2 k) (originalResidueCells2 k) (oppositeObjects (perfectObjects (constantAlgebra (R := k) (Truncated k 4))))
    (fun X hX => koszulOriginalCells_image_compact2 k X hX)
    (fun Y hY => koszulExtCompact_reverse_cells2 k Y.unop hY)
    (koszulCanonicalUnitCells2_isIso k)
    (fun Y hY => koszulCanonicalCounitCompact2_isIso k Y.unop hY)

/-- Actual thick(k_Ai)^op to Perf(Ei) duality. Identification with D_fd(Ai) is a separate theorem. -/
def koszulResiduePerfectEquivalence2 :
    ((originalResidueCells2 k).FullSubcategory)ᵒᵖ ≌ (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).FullSubcategory :=
  (((koszulResiduePerfectOppositeEquivalence2 k).trans
    (oppositeSubcategoryEquivalence (perfectObjects (constantAlgebra (R := k) (Truncated k 4))))).op).trans (opOpEquivalence _)

def koszulResiduePerfectFunctorComparison2 :
    (koszulResiduePerfectEquivalence2 k).functor ⋙ (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).ι ≅
      (originalResidueCells2 k).ι.op ⋙ koszulHomFunctor2 k := Iso.refl _

def koszulResiduePerfectInverseComparison2 :
    (koszulResiduePerfectEquivalence2 k).inverse ⋙ (originalResidueCells2 k).ι.op ≅
      (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).ι ⋙ (koszulReverseHomFunctor2 k).rightOp := Iso.refl _

end
end MaoLuKoszulGenerators
