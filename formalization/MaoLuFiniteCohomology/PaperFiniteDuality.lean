import MaoLuFiniteCohomology.FiniteIdentification
import MaoLuFiniteCohomology.PropertyEquivalence

namespace MaoLuFiniteCohomology
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuInvariants
open MaoLuKoszulRestricted MaoLuKoszulGenerators MaoLuKoszulPerfect MaoLuKoszulAdjunction MaoLuKoszulFunctors
noncomputable section
variable (k : Type) [Field k]

theorem originalFiniteCohomology_eq_cells1 :
    finiteCohomology (dgAlgebra (data1 k)) = originalResidueCells1 k :=
  funext (fun X => propext (original_finiteCohomology_iff_retractCells X))

def finiteCohomologyResidueEquivalence1 :
    (finiteCohomology (dgAlgebra (data1 k))).FullSubcategory ≌ (originalResidueCells1 k).FullSubcategory :=
  propertyIffEquivalence _ _ (fun X => original_finiteCohomology_iff_retractCells X)

def koszulFiniteCohomologyPerfectEquivalence1 :
    (finiteCohomology (dgAlgebra (data1 k))).FullSubcategoryᵒᵖ ≌
      (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).FullSubcategory :=
  (finiteCohomologyResidueEquivalence1 k).op.trans (koszulResiduePerfectEquivalence1 k)

def koszulFiniteCohomologyFunctorComparison1 :
    (koszulFiniteCohomologyPerfectEquivalence1 k).functor ⋙
      (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).ι ≅
        (finiteCohomology (dgAlgebra (data1 k))).ι.op ⋙ koszulHomFunctor1 k := Iso.refl _

def koszulFiniteCohomologyInverseComparison1 :
    (koszulFiniteCohomologyPerfectEquivalence1 k).inverse ⋙
      (finiteCohomology (dgAlgebra (data1 k))).ι.op ≅
        (perfectObjects (constantAlgebra (R := k) (Truncated k 3))).ι ⋙
          (koszulReverseHomFunctor1 k).rightOp := Iso.refl _

theorem koszulCanonicalUnitFiniteCohomology1_isIso
    (X : Derived (dgAlgebra (data1 k))) (hX : finiteCohomology (dgAlgebra (data1 k)) X) :
    IsIso ((koszulDerivedHomAdjunction1 k).unit.app X) :=
  koszulCanonicalUnitCells1_isIso k X ((original_finiteCohomology_iff_retractCells X).1 hX)

theorem originalFiniteCohomology_eq_cells2 :
    finiteCohomology (dgAlgebra (data2 k)) = originalResidueCells2 k :=
  funext (fun X => propext (original_finiteCohomology_iff_retractCells X))

def finiteCohomologyResidueEquivalence2 :
    (finiteCohomology (dgAlgebra (data2 k))).FullSubcategory ≌ (originalResidueCells2 k).FullSubcategory :=
  propertyIffEquivalence _ _ (fun X => original_finiteCohomology_iff_retractCells X)

def koszulFiniteCohomologyPerfectEquivalence2 :
    (finiteCohomology (dgAlgebra (data2 k))).FullSubcategoryᵒᵖ ≌
      (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).FullSubcategory :=
  (finiteCohomologyResidueEquivalence2 k).op.trans (koszulResiduePerfectEquivalence2 k)

def koszulFiniteCohomologyFunctorComparison2 :
    (koszulFiniteCohomologyPerfectEquivalence2 k).functor ⋙
      (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).ι ≅
        (finiteCohomology (dgAlgebra (data2 k))).ι.op ⋙ koszulHomFunctor2 k := Iso.refl _

def koszulFiniteCohomologyInverseComparison2 :
    (koszulFiniteCohomologyPerfectEquivalence2 k).inverse ⋙
      (finiteCohomology (dgAlgebra (data2 k))).ι.op ≅
        (perfectObjects (constantAlgebra (R := k) (Truncated k 4))).ι ⋙
          (koszulReverseHomFunctor2 k).rightOp := Iso.refl _

theorem koszulCanonicalUnitFiniteCohomology2_isIso
    (X : Derived (dgAlgebra (data2 k))) (hX : finiteCohomology (dgAlgebra (data2 k)) X) :
    IsIso ((koszulDerivedHomAdjunction2 k).unit.app X) :=
  koszulCanonicalUnitCells2_isIso k X ((original_finiteCohomology_iff_retractCells X).1 hX)

end
end MaoLuFiniteCohomology

