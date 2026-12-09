import MaoLuKoszulGenerators.ResidueThickClosure
namespace MaoLuKoszulGenerators.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual
noncomputable section
def rational_residueImage1  :=
  koszulHomResidueImage1 ℚ

def rational_regularImage1  :=
  koszulReverseRegularImage1 ℚ

def rational_canonicalResidueUnit1  :=
  koszulCanonicalUnitResidue1_isIso ℚ

def rational_canonicalRegularCounit1  :=
  koszulCanonicalCounitRegular1_isIso ℚ

def rational_residuePerfect1  :=
  koszulResiduePerfectEquivalence1 ℚ

def rational_actualForward1  :=
  koszulResiduePerfectFunctorComparison1 ℚ

def rational_actualInverse1  :=
  koszulResiduePerfectInverseComparison1 ℚ

def rational_originalThickTriangle1  :=
  originalResidueCells1_triangulated ℚ

def rational_residueImage2  :=
  koszulHomResidueImage2 ℚ

def rational_regularImage2  :=
  koszulReverseRegularImage2 ℚ

def rational_canonicalResidueUnit2  :=
  koszulCanonicalUnitResidue2_isIso ℚ

def rational_canonicalRegularCounit2  :=
  koszulCanonicalCounitRegular2_isIso ℚ

def rational_residuePerfect2  :=
  koszulResiduePerfectEquivalence2 ℚ

def rational_actualForward2  :=
  koszulResiduePerfectFunctorComparison2 ℚ

def rational_actualInverse2  :=
  koszulResiduePerfectInverseComparison2 ℚ

def rational_originalThickTriangle2  :=
  originalResidueCells2_triangulated ℚ

def paper_residueImage1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulHomResidueImage1 K

def paper_regularImage1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulReverseRegularImage1 K

def paper_canonicalResidueUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCanonicalUnitResidue1_isIso K

def paper_canonicalRegularCounit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCanonicalCounitRegular1_isIso K

def paper_residuePerfect1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulResiduePerfectEquivalence1 K

def paper_actualForward1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulResiduePerfectFunctorComparison1 K

def paper_actualInverse1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulResiduePerfectInverseComparison1 K

def paper_originalThickTriangle1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidueCells1_triangulated K

def paper_residueImage2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulHomResidueImage2 K

def paper_regularImage2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulReverseRegularImage2 K

def paper_canonicalResidueUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCanonicalUnitResidue2_isIso K

def paper_canonicalRegularCounit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCanonicalCounitRegular2_isIso K

def paper_residuePerfect2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulResiduePerfectEquivalence2 K

def paper_actualForward2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulResiduePerfectFunctorComparison2 K

def paper_actualInverse2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulResiduePerfectInverseComparison2 K

def paper_originalThickTriangle2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalResidueCells2_triangulated K

def characteristic2_residueImage1  :=
  koszulHomResidueImage1 (ZMod 2)

def characteristic2_regularImage1  :=
  koszulReverseRegularImage1 (ZMod 2)

def characteristic2_canonicalResidueUnit1  :=
  koszulCanonicalUnitResidue1_isIso (ZMod 2)

def characteristic2_canonicalRegularCounit1  :=
  koszulCanonicalCounitRegular1_isIso (ZMod 2)

def characteristic2_residuePerfect1  :=
  koszulResiduePerfectEquivalence1 (ZMod 2)

def characteristic2_actualForward1  :=
  koszulResiduePerfectFunctorComparison1 (ZMod 2)

def characteristic2_actualInverse1  :=
  koszulResiduePerfectInverseComparison1 (ZMod 2)

def characteristic2_originalThickTriangle1  :=
  originalResidueCells1_triangulated (ZMod 2)

def characteristic2_residueImage2  :=
  koszulHomResidueImage2 (ZMod 2)

def characteristic2_regularImage2  :=
  koszulReverseRegularImage2 (ZMod 2)

def characteristic2_canonicalResidueUnit2  :=
  koszulCanonicalUnitResidue2_isIso (ZMod 2)

def characteristic2_canonicalRegularCounit2  :=
  koszulCanonicalCounitRegular2_isIso (ZMod 2)

def characteristic2_residuePerfect2  :=
  koszulResiduePerfectEquivalence2 (ZMod 2)

def characteristic2_actualForward2  :=
  koszulResiduePerfectFunctorComparison2 (ZMod 2)

def characteristic2_actualInverse2  :=
  koszulResiduePerfectInverseComparison2 (ZMod 2)

def characteristic2_originalThickTriangle2  :=
  originalResidueCells2_triangulated (ZMod 2)

end
end MaoLuKoszulGenerators.Examples
