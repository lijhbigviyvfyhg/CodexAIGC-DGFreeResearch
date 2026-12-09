import MaoLuCompact.CalabiYau

namespace MaoLuCompact.Examples
open CategoryTheory HomologicalComplex Limits DGAlgebra MaoLuDual
noncomputable section

theorem rational_smooth1 : HomologicallySmooth (MaoLuA1Diagonal.A1 ℚ) := a1_homologically_smooth ℚ
theorem rational_smooth2 : HomologicallySmooth (MaoLuFreeDiagonal.A2 ℚ) := a2_homologically_smooth ℚ
theorem rational_zeroCY1 : ZeroCalabiYau (MaoLuA1Diagonal.A1 ℚ) := a1_zeroCalabiYau ℚ
theorem rational_zeroCY2 : ZeroCalabiYau (MaoLuFreeDiagonal.A2 ℚ) := a2_zeroCalabiYau ℚ
theorem integer_zeroCY1 : ZeroCalabiYau (MaoLuA1Diagonal.A1 ℤ) := a1_zeroCalabiYau ℤ
theorem characteristic2_zeroCY2 : ZeroCalabiYau (MaoLuFreeDiagonal.A2 (ZMod 2)) := a2_zeroCalabiYau (ZMod 2)

theorem paper_zeroCY1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    ZeroCalabiYau (MaoLuA1Diagonal.A1 K) := a1_zeroCalabiYau K
theorem paper_zeroCY2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    ZeroCalabiYau (MaoLuFreeDiagonal.A2 K) := a2_zeroCalabiYau K

theorem paper_koszul_and_zeroCY1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    Nonempty (MaoLuInvariants.FiniteKoszulResolution (MaoLuDG.data1 K)) ∧
      ZeroCalabiYau (MaoLuA1Diagonal.A1 K) := ⟨⟨MaoLuInvariants.koszul1 K⟩,a1_zeroCalabiYau K⟩
theorem paper_koszul_and_zeroCY2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    Nonempty (MaoLuInvariants.FiniteKoszulResolution (MaoLuDG.data2 K)) ∧
      ZeroCalabiYau (MaoLuFreeDiagonal.A2 K) := ⟨⟨MaoLuInvariants.koszul2 K⟩,a2_zeroCalabiYau K⟩

theorem rational_finite_source1_compact :
    IsCompact.{1,1,0} ((strictToHomotopyDerived (MaoLuA1Diagonal.E1 ℚ)).obj (MaoLuA1Diagonal.P1 ℚ)) :=
  finiteCell_derived_compact (MaoLuCY.pairCellData (diagonalCoefficients1 ℚ))
theorem rational_finite_source2_compact :
    IsCompact.{1,1,0} ((strictToHomotopyDerived (MaoLuFreeDiagonal.E2 ℚ)).obj (MaoLuFreeDiagonal.P2 ℚ)) :=
  finiteCell_derived_compact (MaoLuCY.tripleCellData (diagonalCoefficients2 ℚ))

end
end MaoLuCompact.Examples
