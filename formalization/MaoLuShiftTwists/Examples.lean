import MaoLuShiftTwists.UnshiftedNotSurjective

namespace MaoLuShiftTwists.Examples
open MaoLuExt MaoLu41 MaoLuInvariants MaoLuDPicTwists MaoLuCentralBimod
noncomputable section

def rational_tensor1 (g : G1 ℚ) (n : ℤ) := shiftTwistCommuteIso (truncatedAut1 ℚ g) n
theorem rational_commute1 (z : Multiplicative ℤ) (g : G1 ℚ) : Commute (shiftPicard z) (matrixTwist1 ℚ g) := shiftPicard_commute z (truncatedAut1 ℚ g)
theorem rational_embedding1 : Function.Injective (shiftMatrix1 ℚ) := shiftMatrix1_injective ℚ
theorem rational_end_embedding1 : Function.Injective (endShiftMatrix1 ℚ) := endShiftMatrix1_injective ℚ
theorem rational_unshifted_not_surjective1 : ¬Function.Surjective (matrixTwist1 ℚ) := matrixTwist1_not_surjective ℚ
theorem rational_end_unshifted_not_surjective1 : ¬Function.Surjective (endMatrixTwist1 ℚ) := endMatrixTwist1_not_surjective ℚ

def rational_tensor2 (g : G2 ℚ) (n : ℤ) := shiftTwistCommuteIso (truncatedAut2 ℚ g) n
theorem rational_commute2 (z : Multiplicative ℤ) (g : G2 ℚ) : Commute (shiftPicard z) (matrixTwist2 ℚ g) := shiftPicard_commute z (truncatedAut2 ℚ g)
theorem rational_embedding2 : Function.Injective (shiftMatrix2 ℚ) := shiftMatrix2_injective ℚ
theorem rational_end_embedding2 : Function.Injective (endShiftMatrix2 ℚ) := endShiftMatrix2_injective ℚ
theorem rational_unshifted_not_surjective2 : ¬Function.Surjective (matrixTwist2 ℚ) := matrixTwist2_not_surjective ℚ
theorem rational_end_unshifted_not_surjective2 : ¬Function.Surjective (endMatrixTwist2 ℚ) := endMatrixTwist2_not_surjective ℚ

def paper_tensor1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : G1 K) (n : ℤ) := shiftTwistCommuteIso (truncatedAut1 K g) n
theorem paper_commute1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (z : Multiplicative ℤ) (g : G1 K) : Commute (shiftPicard z) (matrixTwist1 K g) := shiftPicard_commute z (truncatedAut1 K g)
theorem paper_embedding1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (shiftMatrix1 K) := shiftMatrix1_injective K
theorem paper_end_embedding1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (endShiftMatrix1 K) := endShiftMatrix1_injective K
theorem paper_unshifted_not_surjective1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : ¬Function.Surjective (matrixTwist1 K) := matrixTwist1_not_surjective K
theorem paper_end_unshifted_not_surjective1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : ¬Function.Surjective (endMatrixTwist1 K) := endMatrixTwist1_not_surjective K

def paper_tensor2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (g : G2 K) (n : ℤ) := shiftTwistCommuteIso (truncatedAut2 K g) n
theorem paper_commute2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (z : Multiplicative ℤ) (g : G2 K) : Commute (shiftPicard z) (matrixTwist2 K g) := shiftPicard_commute z (truncatedAut2 K g)
theorem paper_embedding2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (shiftMatrix2 K) := shiftMatrix2_injective K
theorem paper_end_embedding2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (endShiftMatrix2 K) := endShiftMatrix2_injective K
theorem paper_unshifted_not_surjective2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : ¬Function.Surjective (matrixTwist2 K) := matrixTwist2_not_surjective K
theorem paper_end_unshifted_not_surjective2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : ¬Function.Surjective (endMatrixTwist2 K) := endMatrixTwist2_not_surjective K

def characteristic2_tensor1 (g : G1 (ZMod 2)) (n : ℤ) := shiftTwistCommuteIso (truncatedAut1 (ZMod 2) g) n
theorem characteristic2_commute1 (z : Multiplicative ℤ) (g : G1 (ZMod 2)) : Commute (shiftPicard z) (matrixTwist1 (ZMod 2) g) := shiftPicard_commute z (truncatedAut1 (ZMod 2) g)
theorem characteristic2_embedding1 : Function.Injective (shiftMatrix1 (ZMod 2)) := shiftMatrix1_injective (ZMod 2)
theorem characteristic2_end_embedding1 : Function.Injective (endShiftMatrix1 (ZMod 2)) := endShiftMatrix1_injective (ZMod 2)
theorem characteristic2_unshifted_not_surjective1 : ¬Function.Surjective (matrixTwist1 (ZMod 2)) := matrixTwist1_not_surjective (ZMod 2)
theorem characteristic2_end_unshifted_not_surjective1 : ¬Function.Surjective (endMatrixTwist1 (ZMod 2)) := endMatrixTwist1_not_surjective (ZMod 2)

def characteristic2_tensor2 (g : G2 (ZMod 2)) (n : ℤ) := shiftTwistCommuteIso (truncatedAut2 (ZMod 2) g) n
theorem characteristic2_commute2 (z : Multiplicative ℤ) (g : G2 (ZMod 2)) : Commute (shiftPicard z) (matrixTwist2 (ZMod 2) g) := shiftPicard_commute z (truncatedAut2 (ZMod 2) g)
theorem characteristic2_embedding2 : Function.Injective (shiftMatrix2 (ZMod 2)) := shiftMatrix2_injective (ZMod 2)
theorem characteristic2_end_embedding2 : Function.Injective (endShiftMatrix2 (ZMod 2)) := endShiftMatrix2_injective (ZMod 2)
theorem characteristic2_unshifted_not_surjective2 : ¬Function.Surjective (matrixTwist2 (ZMod 2)) := matrixTwist2_not_surjective (ZMod 2)
theorem characteristic2_end_unshifted_not_surjective2 : ¬Function.Surjective (endMatrixTwist2 (ZMod 2)) := endMatrixTwist2_not_surjective (ZMod 2)

def integer_tensor1 (σ : Truncated ℤ 3 ≃ₐ[ℤ] Truncated ℤ 3) (n : ℤ) := shiftTwistCommuteIso σ n
def integer_tensor2 (σ : Truncated ℤ 4 ≃ₐ[ℤ] Truncated ℤ 4) (n : ℤ) := shiftTwistCommuteIso σ n
def rational_derived_tensor1 (g : G1 ℚ) (n : ℤ) := derivedShiftTwistCommuteIso (truncatedAut1 ℚ g) n
def rational_derived_tensor2 (g : G2 ℚ) (n : ℤ) := derivedShiftTwistCommuteIso (truncatedAut2 ℚ g) n

end
end MaoLuShiftTwists.Examples

