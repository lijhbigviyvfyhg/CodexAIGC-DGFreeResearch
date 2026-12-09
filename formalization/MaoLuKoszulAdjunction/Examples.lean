import MaoLuKoszulAdjunction.PaperGeneratorUnits
namespace MaoLuKoszulAdjunction.Examples
open DGAlgebra MaoLuBimod MaoLuDG MaoLuExt MaoLuKoszulBimodules
noncomputable section
def rational_strictAdjunction1  :=
  strictHomAdjunction (koszulBimodule1 ℚ)

def rational_homotopyAdjunction1  :=
  homotopyHomAdjunction (koszulBimodule1 ℚ)

def rational_derivedAdjunction1  :=
  derivedHomAdjunction (koszulBimodule1 ℚ)

def rational_existingAdjunction1  :=
  existingDerivedHomAdjunction (koszulBimodule1 ℚ)

def rational_paperAdjunction1  :=
  koszulDerivedHomAdjunction1 ℚ

def rational_paperUnit1  :=
  koszulDerivedBidualUnit1 ℚ

def rational_paperCounit1  :=
  koszulDerivedBidualCounit1 ℚ

def rational_regularUnit1  :=
  koszulDerivedUnitRegular1_isIso ℚ

def rational_residueCounit1  :=
  koszulDerivedCounitResidue1_isIso ℚ

def rational_projectiveHomKinjective1  :=
  koszulProjectiveHomImage1_isKInjective ℚ (regularModule (dgAlgebra (data1 ℚ))) (isKProjective_regularModule _)

def rational_strictAdjunction2  :=
  strictHomAdjunction (koszulBimodule2 ℚ)

def rational_homotopyAdjunction2  :=
  homotopyHomAdjunction (koszulBimodule2 ℚ)

def rational_derivedAdjunction2  :=
  derivedHomAdjunction (koszulBimodule2 ℚ)

def rational_existingAdjunction2  :=
  existingDerivedHomAdjunction (koszulBimodule2 ℚ)

def rational_paperAdjunction2  :=
  koszulDerivedHomAdjunction2 ℚ

def rational_paperUnit2  :=
  koszulDerivedBidualUnit2 ℚ

def rational_paperCounit2  :=
  koszulDerivedBidualCounit2 ℚ

def rational_regularUnit2  :=
  koszulDerivedUnitRegular2_isIso ℚ

def rational_residueCounit2  :=
  koszulDerivedCounitResidue2_isIso ℚ

def rational_projectiveHomKinjective2  :=
  koszulProjectiveHomImage2_isKInjective ℚ (regularModule (dgAlgebra (data2 ℚ))) (isKProjective_regularModule _)

def paper_strictAdjunction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  strictHomAdjunction (koszulBimodule1 K)

def paper_homotopyAdjunction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  homotopyHomAdjunction (koszulBimodule1 K)

def paper_derivedAdjunction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  derivedHomAdjunction (koszulBimodule1 K)

def paper_existingAdjunction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  existingDerivedHomAdjunction (koszulBimodule1 K)

def paper_paperAdjunction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedHomAdjunction1 K

def paper_paperUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedBidualUnit1 K

def paper_paperCounit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedBidualCounit1 K

def paper_regularUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedUnitRegular1_isIso K

def paper_residueCounit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedCounitResidue1_isIso K

def paper_projectiveHomKinjective1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulProjectiveHomImage1_isKInjective K (regularModule (dgAlgebra (data1 K))) (isKProjective_regularModule _)

def paper_strictAdjunction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  strictHomAdjunction (koszulBimodule2 K)

def paper_homotopyAdjunction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  homotopyHomAdjunction (koszulBimodule2 K)

def paper_derivedAdjunction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  derivedHomAdjunction (koszulBimodule2 K)

def paper_existingAdjunction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  existingDerivedHomAdjunction (koszulBimodule2 K)

def paper_paperAdjunction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedHomAdjunction2 K

def paper_paperUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedBidualUnit2 K

def paper_paperCounit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedBidualCounit2 K

def paper_regularUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedUnitRegular2_isIso K

def paper_residueCounit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulDerivedCounitResidue2_isIso K

def paper_projectiveHomKinjective2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulProjectiveHomImage2_isKInjective K (regularModule (dgAlgebra (data2 K))) (isKProjective_regularModule _)

def characteristic2_strictAdjunction1  :=
  strictHomAdjunction (koszulBimodule1 (ZMod 2))

def characteristic2_homotopyAdjunction1  :=
  homotopyHomAdjunction (koszulBimodule1 (ZMod 2))

def characteristic2_derivedAdjunction1  :=
  derivedHomAdjunction (koszulBimodule1 (ZMod 2))

def characteristic2_existingAdjunction1  :=
  existingDerivedHomAdjunction (koszulBimodule1 (ZMod 2))

def characteristic2_paperAdjunction1  :=
  koszulDerivedHomAdjunction1 (ZMod 2)

def characteristic2_paperUnit1  :=
  koszulDerivedBidualUnit1 (ZMod 2)

def characteristic2_paperCounit1  :=
  koszulDerivedBidualCounit1 (ZMod 2)

def characteristic2_regularUnit1  :=
  koszulDerivedUnitRegular1_isIso (ZMod 2)

def characteristic2_residueCounit1  :=
  koszulDerivedCounitResidue1_isIso (ZMod 2)

def characteristic2_projectiveHomKinjective1  :=
  koszulProjectiveHomImage1_isKInjective (ZMod 2) (regularModule (dgAlgebra (data1 (ZMod 2)))) (isKProjective_regularModule _)

def characteristic2_strictAdjunction2  :=
  strictHomAdjunction (koszulBimodule2 (ZMod 2))

def characteristic2_homotopyAdjunction2  :=
  homotopyHomAdjunction (koszulBimodule2 (ZMod 2))

def characteristic2_derivedAdjunction2  :=
  derivedHomAdjunction (koszulBimodule2 (ZMod 2))

def characteristic2_existingAdjunction2  :=
  existingDerivedHomAdjunction (koszulBimodule2 (ZMod 2))

def characteristic2_paperAdjunction2  :=
  koszulDerivedHomAdjunction2 (ZMod 2)

def characteristic2_paperUnit2  :=
  koszulDerivedBidualUnit2 (ZMod 2)

def characteristic2_paperCounit2  :=
  koszulDerivedBidualCounit2 (ZMod 2)

def characteristic2_regularUnit2  :=
  koszulDerivedUnitRegular2_isIso (ZMod 2)

def characteristic2_residueCounit2  :=
  koszulDerivedCounitResidue2_isIso (ZMod 2)

def characteristic2_projectiveHomKinjective2  :=
  koszulProjectiveHomImage2_isKInjective (ZMod 2) (regularModule (dgAlgebra (data2 (ZMod 2)))) (isKProjective_regularModule _)

end
end MaoLuKoszulAdjunction.Examples
