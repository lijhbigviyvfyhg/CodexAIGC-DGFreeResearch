import MaoLuCentralBimod.ShiftPicard

namespace MaoLuCentralBimod.Examples
open MaoLuExt
noncomputable section

def rational_tensor1 (n m : ℤ) := shiftTensorIso (R := ℚ) (S := Truncated ℚ 3) n m
def rational_tensor2 (n m : ℤ) := shiftTensorIso (R := ℚ) (S := Truncated ℚ 4) n m
theorem rational_flat1 (n : ℤ) : MaoLuDerivedTensor.IsBimoduleKFlat (centralShift (R := ℚ) (S := Truncated ℚ 3) n) := centralShift_kFlat n
theorem rational_flat2 (n : ℤ) : MaoLuDerivedTensor.IsBimoduleKFlat (centralShift (R := ℚ) (S := Truncated ℚ 4) n) := centralShift_kFlat n
theorem rational_embedding1 : Function.Injective (shiftPicard (k := ℚ) (S := Truncated ℚ 3)) := shiftPicard_injective
theorem rational_embedding2 : Function.Injective (shiftPicard (k := ℚ) (S := Truncated ℚ 4)) := shiftPicard_injective
theorem rational_end_embedding1 : Function.Injective (endShiftPicard1 ℚ) := endShiftPicard1_injective ℚ
theorem rational_end_embedding2 : Function.Injective (endShiftPicard2 ℚ) := endShiftPicard2_injective ℚ

def paper_tensor1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n m : ℤ) := shiftTensorIso (R := K) (S := Truncated K 3) n m
def paper_tensor2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n m : ℤ) := shiftTensorIso (R := K) (S := Truncated K 4) n m
theorem paper_flat1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℤ) : MaoLuDerivedTensor.IsBimoduleKFlat (centralShift (R := K) (S := Truncated K 3) n) := centralShift_kFlat n
theorem paper_flat2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (n : ℤ) : MaoLuDerivedTensor.IsBimoduleKFlat (centralShift (R := K) (S := Truncated K 4) n) := centralShift_kFlat n
theorem paper_embedding1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (shiftPicard (k := K) (S := Truncated K 3)) := shiftPicard_injective
theorem paper_embedding2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (shiftPicard (k := K) (S := Truncated K 4)) := shiftPicard_injective
theorem paper_end_embedding1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (endShiftPicard1 K) := endShiftPicard1_injective K
theorem paper_end_embedding2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : Function.Injective (endShiftPicard2 K) := endShiftPicard2_injective K

def characteristic2_tensor1 (n m : ℤ) := shiftTensorIso (R := ZMod 2) (S := Truncated (ZMod 2) 3) n m
def characteristic2_tensor2 (n m : ℤ) := shiftTensorIso (R := ZMod 2) (S := Truncated (ZMod 2) 4) n m
theorem characteristic2_flat1 (n : ℤ) : MaoLuDerivedTensor.IsBimoduleKFlat (centralShift (R := ZMod 2) (S := Truncated (ZMod 2) 3) n) := centralShift_kFlat n
theorem characteristic2_flat2 (n : ℤ) : MaoLuDerivedTensor.IsBimoduleKFlat (centralShift (R := ZMod 2) (S := Truncated (ZMod 2) 4) n) := centralShift_kFlat n
theorem characteristic2_embedding1 : Function.Injective (shiftPicard (k := ZMod 2) (S := Truncated (ZMod 2) 3)) := shiftPicard_injective
theorem characteristic2_embedding2 : Function.Injective (shiftPicard (k := ZMod 2) (S := Truncated (ZMod 2) 4)) := shiftPicard_injective
theorem characteristic2_end_embedding1 : Function.Injective (endShiftPicard1 (ZMod 2)) := endShiftPicard1_injective (ZMod 2)
theorem characteristic2_end_embedding2 : Function.Injective (endShiftPicard2 (ZMod 2)) := endShiftPicard2_injective (ZMod 2)

def integer_tensor1 (n m : ℤ) := shiftTensorIso (R := ℤ) (S := Truncated ℤ 3) n m
def integer_tensor2 (n m : ℤ) := shiftTensorIso (R := ℤ) (S := Truncated ℤ 4) n m
theorem integer_flat1 (n : ℤ) : MaoLuDerivedTensor.IsBimoduleKFlat (centralShift (R := ℤ) (S := Truncated ℤ 3) n) := centralShift_kFlat n
theorem integer_flat2 (n : ℤ) : MaoLuDerivedTensor.IsBimoduleKFlat (centralShift (R := ℤ) (S := Truncated ℤ 4) n) := centralShift_kFlat n
theorem integer_classes1 : Function.Injective (centralShiftClass (R := ℤ) (S := Truncated ℤ 3)) := centralShiftClass_injective
theorem integer_classes2 : Function.Injective (centralShiftClass (R := ℤ) (S := Truncated ℤ 4)) := centralShiftClass_injective

def rational_derived_tensor1 (n m : ℤ) := derivedShiftTensorIso (k := ℚ) (S := Truncated ℚ 3) n m
def rational_derived_tensor2 (n m : ℤ) := derivedShiftTensorIso (k := ℚ) (S := Truncated ℚ 4) n m

end
end MaoLuCentralBimod.Examples
