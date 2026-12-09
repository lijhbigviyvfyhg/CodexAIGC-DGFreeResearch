import MaoLuKoszulRestricted.PaperFunctorComparison
import MaoLuKoszulRestricted.GeneratedMinimality
import MaoLuKoszulRestricted.CompactCharacterization
namespace MaoLuKoszulRestricted.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual
noncomputable section
def rational_perfectEquivalence1  :=
  koszulPerfectResidueEquivalence1 ℚ

def rational_actualForward1  :=
  koszulPerfectResidueFunctorComparison1 ℚ

def rational_actualInverse1  :=
  koszulPerfectResidueInverseComparison1 ℚ

def rational_compactImage1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulCompact_image1 ℚ X hX

def rational_reverseCompact1 (Y : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hY : koszulResidueCells1 ℚ Y)  :=
  koszulResidueCells_reverse_compact1 ℚ Y hY

def rational_canonicalCounit1 (Y : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hY : koszulResidueCells1 ℚ Y)  :=
  paperCounit1_retractCells ℚ Y hY

def rational_thickTriangle1  :=
  koszulResidueCells1_triangulated ℚ

def rational_imageCharacterization1 (Y : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 3)))  :=
  koszulResidueCells1_iff ℚ Y

def rational_perfectEquivalence2  :=
  koszulPerfectResidueEquivalence2 ℚ

def rational_actualForward2  :=
  koszulPerfectResidueFunctorComparison2 ℚ

def rational_actualInverse2  :=
  koszulPerfectResidueInverseComparison2 ℚ

def rational_compactImage2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulCompact_image2 ℚ X hX

def rational_reverseCompact2 (Y : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hY : koszulResidueCells2 ℚ Y)  :=
  koszulResidueCells_reverse_compact2 ℚ Y hY

def rational_canonicalCounit2 (Y : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hY : koszulResidueCells2 ℚ Y)  :=
  paperCounit2_retractCells ℚ Y hY

def rational_thickTriangle2  :=
  koszulResidueCells2_triangulated ℚ

def rational_imageCharacterization2 (Y : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 4)))  :=
  koszulResidueCells2_iff ℚ Y

def paper_perfectEquivalence1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulPerfectResidueEquivalence1 K

def paper_actualForward1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulPerfectResidueFunctorComparison1 K

def paper_actualInverse1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulPerfectResidueInverseComparison1 K

def paper_compactImage1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulCompact_image1 K X hX

def paper_reverseCompact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (constantAlgebra (R := K) (Truncated K 3))) (hY : koszulResidueCells1 K Y)  :=
  koszulResidueCells_reverse_compact1 K Y hY

def paper_canonicalCounit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (constantAlgebra (R := K) (Truncated K 3))) (hY : koszulResidueCells1 K Y)  :=
  paperCounit1_retractCells K Y hY

def paper_thickTriangle1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulResidueCells1_triangulated K

def paper_imageCharacterization1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (constantAlgebra (R := K) (Truncated K 3)))  :=
  koszulResidueCells1_iff K Y

def paper_perfectEquivalence2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulPerfectResidueEquivalence2 K

def paper_actualForward2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulPerfectResidueFunctorComparison2 K

def paper_actualInverse2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulPerfectResidueInverseComparison2 K

def paper_compactImage2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulCompact_image2 K X hX

def paper_reverseCompact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (constantAlgebra (R := K) (Truncated K 4))) (hY : koszulResidueCells2 K Y)  :=
  koszulResidueCells_reverse_compact2 K Y hY

def paper_canonicalCounit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (constantAlgebra (R := K) (Truncated K 4))) (hY : koszulResidueCells2 K Y)  :=
  paperCounit2_retractCells K Y hY

def paper_thickTriangle2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulResidueCells2_triangulated K

def paper_imageCharacterization2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (Y : Derived (constantAlgebra (R := K) (Truncated K 4)))  :=
  koszulResidueCells2_iff K Y

def characteristic2_perfectEquivalence1  :=
  koszulPerfectResidueEquivalence1 (ZMod 2)

def characteristic2_actualForward1  :=
  koszulPerfectResidueFunctorComparison1 (ZMod 2)

def characteristic2_actualInverse1  :=
  koszulPerfectResidueInverseComparison1 (ZMod 2)

def characteristic2_compactImage1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulCompact_image1 (ZMod 2) X hX

def characteristic2_reverseCompact1 (Y : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hY : koszulResidueCells1 (ZMod 2) Y)  :=
  koszulResidueCells_reverse_compact1 (ZMod 2) Y hY

def characteristic2_canonicalCounit1 (Y : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hY : koszulResidueCells1 (ZMod 2) Y)  :=
  paperCounit1_retractCells (ZMod 2) Y hY

def characteristic2_thickTriangle1  :=
  koszulResidueCells1_triangulated (ZMod 2)

def characteristic2_imageCharacterization1 (Y : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)))  :=
  koszulResidueCells1_iff (ZMod 2) Y

def characteristic2_perfectEquivalence2  :=
  koszulPerfectResidueEquivalence2 (ZMod 2)

def characteristic2_actualForward2  :=
  koszulPerfectResidueFunctorComparison2 (ZMod 2)

def characteristic2_actualInverse2  :=
  koszulPerfectResidueInverseComparison2 (ZMod 2)

def characteristic2_compactImage2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulCompact_image2 (ZMod 2) X hX

def characteristic2_reverseCompact2 (Y : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hY : koszulResidueCells2 (ZMod 2) Y)  :=
  koszulResidueCells_reverse_compact2 (ZMod 2) Y hY

def characteristic2_canonicalCounit2 (Y : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hY : koszulResidueCells2 (ZMod 2) Y)  :=
  paperCounit2_retractCells (ZMod 2) Y hY

def characteristic2_thickTriangle2  :=
  koszulResidueCells2_triangulated (ZMod 2)

def characteristic2_imageCharacterization2 (Y : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)))  :=
  koszulResidueCells2_iff (ZMod 2) Y

end
end MaoLuKoszulRestricted.Examples
