import MaoLuKoszulRestricted.PaperRestricted

namespace MaoLuKoszulRestricted
open CategoryTheory DGAlgebra MaoLuKoszulFunctors MaoLuKoszulPerfect
open MaoLuDG MaoLuExt MaoLuKoszulDual
noncomputable section
variable (k : Type) [Field k]

/-- The constructed equivalence is exactly the existing actual derived Hom on inclusion. -/
def koszulPerfectResidueFunctorComparison1 :
    (koszulPerfectResidueEquivalence1 k).functor ⋙ (koszulResidueCells1 k).ι ≅
      (perfectObjects (dgAlgebra (data1 k))).ι.op ⋙ koszulHomFunctor1 k :=
  Iso.refl _

/-- Its actual inverse is the fixed reverse Hom, with the contravariant convention retained. -/
def koszulPerfectResidueInverseComparison1 :
    (koszulPerfectResidueEquivalence1 k).inverse ⋙ (perfectObjects (dgAlgebra (data1 k))).ι.op ≅
      (koszulResidueCells1 k).ι ⋙ (koszulReverseHomFunctor1 k).rightOp :=
  Iso.refl _

/-- The constructed equivalence is exactly the existing actual derived Hom on inclusion. -/
def koszulPerfectResidueFunctorComparison2 :
    (koszulPerfectResidueEquivalence2 k).functor ⋙ (koszulResidueCells2 k).ι ≅
      (perfectObjects (dgAlgebra (data2 k))).ι.op ⋙ koszulHomFunctor2 k :=
  Iso.refl _

/-- Its actual inverse is the fixed reverse Hom, with the contravariant convention retained. -/
def koszulPerfectResidueInverseComparison2 :
    (koszulPerfectResidueEquivalence2 k).inverse ⋙ (perfectObjects (dgAlgebra (data2 k))).ι.op ≅
      (koszulResidueCells2 k).ι ⋙ (koszulReverseHomFunctor2 k).rightOp :=
  Iso.refl _

end
end MaoLuKoszulRestricted
