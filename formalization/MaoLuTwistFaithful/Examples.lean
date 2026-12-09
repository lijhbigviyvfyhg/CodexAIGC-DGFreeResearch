import MaoLuTwistFaithful.Nontriviality

namespace MaoLuTwistFaithful.Examples
open MaoLuDPicTwists MaoLu41
noncomputable section

theorem rational_injective1 : Function.Injective (matrixTwist1 ℚ) := matrixTwist1_injective ℚ
theorem rational_injective2 : Function.Injective (matrixTwist2 ℚ) := matrixTwist2_injective ℚ
theorem paper_injective1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (matrixTwist1 K) := matrixTwist1_injective K
theorem paper_injective2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (matrixTwist2 K) := matrixTwist2_injective K
theorem characteristic2_injective1 : Function.Injective (matrixTwist1 (ZMod 2)) := matrixTwist1_injective (ZMod 2)
theorem characteristic2_injective2 : Function.Injective (matrixTwist2 (ZMod 2)) := matrixTwist2_injective (ZMod 2)

theorem rational_end_injective1 : Function.Injective (endMatrixTwist1 ℚ) := endMatrixTwist1_injective ℚ
theorem rational_end_injective2 : Function.Injective (endMatrixTwist2 ℚ) := endMatrixTwist2_injective ℚ
theorem paper_end_injective1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (endMatrixTwist1 K) := endMatrixTwist1_injective K
theorem paper_end_injective2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (endMatrixTwist2 K) := endMatrixTwist2_injective K
theorem characteristic2_end_injective1 : Function.Injective (endMatrixTwist1 (ZMod 2)) := endMatrixTwist1_injective (ZMod 2)
theorem characteristic2_end_injective2 : Function.Injective (endMatrixTwist2 (ZMod 2)) := endMatrixTwist2_injective (ZMod 2)

theorem rational_nontrivial1 : matrixTwist1 ℚ (u1 1) ≠ 1 := matrixTwist1_nontrivial ℚ
theorem rational_nontrivial2 : matrixTwist2 ℚ (u2 1 1) ≠ 1 := matrixTwist2_nontrivial ℚ
theorem paper_nontrivial1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : matrixTwist1 K (u1 1) ≠ 1 := matrixTwist1_nontrivial K
theorem paper_nontrivial2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : matrixTwist2 K (u2 1 1) ≠ 1 := matrixTwist2_nontrivial K
theorem characteristic2_nontrivial1 : matrixTwist1 (ZMod 2) (u1 1) ≠ 1 := matrixTwist1_nontrivial (ZMod 2)
theorem characteristic2_nontrivial2 : matrixTwist2 (ZMod 2) (u2 1 1) ≠ 1 := matrixTwist2_nontrivial (ZMod 2)

theorem rational_end_nontrivial1 : endMatrixTwist1 ℚ (u1 1) ≠ 1 := endMatrixTwist1_nontrivial ℚ
theorem rational_end_nontrivial2 : endMatrixTwist2 ℚ (u2 1 1) ≠ 1 := endMatrixTwist2_nontrivial ℚ
theorem paper_end_nontrivial1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : endMatrixTwist1 K (u1 1) ≠ 1 := endMatrixTwist1_nontrivial K
theorem paper_end_nontrivial2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : endMatrixTwist2 K (u2 1 1) ≠ 1 := endMatrixTwist2_nontrivial K
theorem characteristic2_end_nontrivial1 : endMatrixTwist1 (ZMod 2) (u1 1) ≠ 1 := endMatrixTwist1_nontrivial (ZMod 2)
theorem characteristic2_end_nontrivial2 : endMatrixTwist2 (ZMod 2) (u2 1 1) ≠ 1 := endMatrixTwist2_nontrivial (ZMod 2)

end
end MaoLuTwistFaithful.Examples
