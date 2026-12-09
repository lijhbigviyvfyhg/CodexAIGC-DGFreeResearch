import MaoLuKoszulShift.PaperDerivedModels
namespace MaoLuKoszulShift.Examples
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
def rational_shiftNat1  :=
  signedHomShiftNatIso (koszulBimodule1 ℚ) (-3)

def rational_sourceShift1  :=
  homSourceShiftIso (koszulBimodule1 ℚ) (regularModule (dgAlgebra (data1 ℚ))) 2

def rational_coneIso1  :=
  homConeIso (koszulBimodule1 ℚ) (0 : (regularModule (dgAlgebra (data1 ℚ))) ⟶ (regularModule (dgAlgebra (data1 ℚ))))

def rational_shiftModel1  :=
  koszulShiftRegularModel1 ℚ (-2)

def rational_coneModel1  :=
  koszulConeRegularModel1 ℚ (0 : (regularModule (dgAlgebra (data1 ℚ))) ⟶ (regularModule (dgAlgebra (data1 ℚ))))

def rational_reverseShiftModel1  :=
  koszulReverseShiftModel1 ℚ (regularModule (opposite (constantAlgebra (R := ℚ) (Truncated ℚ 3)))) 3

def rational_reverseConeModel1  :=
  koszulReverseConeModel1 ℚ (0 : (regularModule (opposite (constantAlgebra (R := ℚ) (Truncated ℚ 3)))) ⟶ (regularModule (opposite (constantAlgebra (R := ℚ) (Truncated ℚ 3)))))

def rational_shiftNat2  :=
  signedHomShiftNatIso (koszulBimodule2 ℚ) (-3)

def rational_sourceShift2  :=
  homSourceShiftIso (koszulBimodule2 ℚ) (regularModule (dgAlgebra (data2 ℚ))) 2

def rational_coneIso2  :=
  homConeIso (koszulBimodule2 ℚ) (0 : (regularModule (dgAlgebra (data2 ℚ))) ⟶ (regularModule (dgAlgebra (data2 ℚ))))

def rational_shiftModel2  :=
  koszulShiftRegularModel2 ℚ (-2)

def rational_coneModel2  :=
  koszulConeRegularModel2 ℚ (0 : (regularModule (dgAlgebra (data2 ℚ))) ⟶ (regularModule (dgAlgebra (data2 ℚ))))

def rational_reverseShiftModel2  :=
  koszulReverseShiftModel2 ℚ (regularModule (opposite (constantAlgebra (R := ℚ) (Truncated ℚ 4)))) 3

def rational_reverseConeModel2  :=
  koszulReverseConeModel2 ℚ (0 : (regularModule (opposite (constantAlgebra (R := ℚ) (Truncated ℚ 4)))) ⟶ (regularModule (opposite (constantAlgebra (R := ℚ) (Truncated ℚ 4)))))

def paper_shiftNat1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  signedHomShiftNatIso (koszulBimodule1 K) (-3)

def paper_sourceShift1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  homSourceShiftIso (koszulBimodule1 K) (regularModule (dgAlgebra (data1 K))) 2

def paper_coneIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  homConeIso (koszulBimodule1 K) (0 : (regularModule (dgAlgebra (data1 K))) ⟶ (regularModule (dgAlgebra (data1 K))))

def paper_shiftModel1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulShiftRegularModel1 K (-2)

def paper_coneModel1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulConeRegularModel1 K (0 : (regularModule (dgAlgebra (data1 K))) ⟶ (regularModule (dgAlgebra (data1 K))))

def paper_reverseShiftModel1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulReverseShiftModel1 K (regularModule (opposite (constantAlgebra (R := K) (Truncated K 3)))) 3

def paper_reverseConeModel1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulReverseConeModel1 K (0 : (regularModule (opposite (constantAlgebra (R := K) (Truncated K 3)))) ⟶ (regularModule (opposite (constantAlgebra (R := K) (Truncated K 3)))))

def paper_shiftNat2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  signedHomShiftNatIso (koszulBimodule2 K) (-3)

def paper_sourceShift2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  homSourceShiftIso (koszulBimodule2 K) (regularModule (dgAlgebra (data2 K))) 2

def paper_coneIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  homConeIso (koszulBimodule2 K) (0 : (regularModule (dgAlgebra (data2 K))) ⟶ (regularModule (dgAlgebra (data2 K))))

def paper_shiftModel2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulShiftRegularModel2 K (-2)

def paper_coneModel2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulConeRegularModel2 K (0 : (regularModule (dgAlgebra (data2 K))) ⟶ (regularModule (dgAlgebra (data2 K))))

def paper_reverseShiftModel2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulReverseShiftModel2 K (regularModule (opposite (constantAlgebra (R := K) (Truncated K 4)))) 3

def paper_reverseConeModel2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulReverseConeModel2 K (0 : (regularModule (opposite (constantAlgebra (R := K) (Truncated K 4)))) ⟶ (regularModule (opposite (constantAlgebra (R := K) (Truncated K 4)))))

def characteristic2_shiftNat1  :=
  signedHomShiftNatIso (koszulBimodule1 (ZMod 2)) (-3)

def characteristic2_sourceShift1  :=
  homSourceShiftIso (koszulBimodule1 (ZMod 2)) (regularModule (dgAlgebra (data1 (ZMod 2)))) 2

def characteristic2_coneIso1  :=
  homConeIso (koszulBimodule1 (ZMod 2)) (0 : (regularModule (dgAlgebra (data1 (ZMod 2)))) ⟶ (regularModule (dgAlgebra (data1 (ZMod 2)))))

def characteristic2_shiftModel1  :=
  koszulShiftRegularModel1 (ZMod 2) (-2)

def characteristic2_coneModel1  :=
  koszulConeRegularModel1 (ZMod 2) (0 : (regularModule (dgAlgebra (data1 (ZMod 2)))) ⟶ (regularModule (dgAlgebra (data1 (ZMod 2)))))

def characteristic2_reverseShiftModel1  :=
  koszulReverseShiftModel1 (ZMod 2) (regularModule (opposite (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)))) 3

def characteristic2_reverseConeModel1  :=
  koszulReverseConeModel1 (ZMod 2) (0 : (regularModule (opposite (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)))) ⟶ (regularModule (opposite (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)))))

def characteristic2_shiftNat2  :=
  signedHomShiftNatIso (koszulBimodule2 (ZMod 2)) (-3)

def characteristic2_sourceShift2  :=
  homSourceShiftIso (koszulBimodule2 (ZMod 2)) (regularModule (dgAlgebra (data2 (ZMod 2)))) 2

def characteristic2_coneIso2  :=
  homConeIso (koszulBimodule2 (ZMod 2)) (0 : (regularModule (dgAlgebra (data2 (ZMod 2)))) ⟶ (regularModule (dgAlgebra (data2 (ZMod 2)))))

def characteristic2_shiftModel2  :=
  koszulShiftRegularModel2 (ZMod 2) (-2)

def characteristic2_coneModel2  :=
  koszulConeRegularModel2 (ZMod 2) (0 : (regularModule (dgAlgebra (data2 (ZMod 2)))) ⟶ (regularModule (dgAlgebra (data2 (ZMod 2)))))

def characteristic2_reverseShiftModel2  :=
  koszulReverseShiftModel2 (ZMod 2) (regularModule (opposite (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)))) 3

def characteristic2_reverseConeModel2  :=
  koszulReverseConeModel2 (ZMod 2) (0 : (regularModule (opposite (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)))) ⟶ (regularModule (opposite (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)))))

end
end MaoLuKoszulShift.Examples
