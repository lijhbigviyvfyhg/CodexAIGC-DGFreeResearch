import MaoLuBimoduleNormalForms.ShiftEndomorphismGraphs

namespace MaoLuBimoduleNormalForms.Examples
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuBimod MaoLuQuasiIsoPicard
noncomputable section

def rational_rank_one_model3 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) P) :=
  truncated3_every_tilting_rankOneModel P hP

def rational_twisted_stalk3 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) P) :=
  truncated3_every_tilting_twistedStalk P hP

def rational_shift_graph3 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3)) P) :=
  truncated3_every_tilting_shiftEndomorphismGraph P hP

def rational_stalk_shift_bridge3 (p : ℤ) (φ : (MaoLuExt.Truncated ℚ 3)→ₐ[ℚ](MaoLuExt.Truncated ℚ 3)) :=
  twistedStalkRestrictedShiftIso p φ

def rational_central_restriction3 (M : LeftModule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 3))) (φ : (MaoLuExt.Truncated ℚ 3)→ₐ[ℚ](MaoLuExt.Truncated ℚ 3)) :=
  scalarCentralBimoduleIso M φ

def rational_rank_one_model4 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) P) :=
  truncated4_every_tilting_rankOneModel P hP

def rational_twisted_stalk4 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) P) :=
  truncated4_every_tilting_twistedStalk P hP

def rational_shift_graph4 (P : DerivedBimodule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4)) P) :=
  truncated4_every_tilting_shiftEndomorphismGraph P hP

def rational_stalk_shift_bridge4 (p : ℤ) (φ : (MaoLuExt.Truncated ℚ 4)→ₐ[ℚ](MaoLuExt.Truncated ℚ 4)) :=
  twistedStalkRestrictedShiftIso p φ

def rational_central_restriction4 (M : LeftModule (constantAlgebra (R := ℚ) (MaoLuExt.Truncated ℚ 4))) (φ : (MaoLuExt.Truncated ℚ 4)→ₐ[ℚ](MaoLuExt.Truncated ℚ 4)) :=
  scalarCentralBimoduleIso M φ

def paper_rank_one_model3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) P) :=
  truncated3_every_tilting_rankOneModel P hP

def paper_twisted_stalk3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) P) :=
  truncated3_every_tilting_twistedStalk P hP

def paper_shift_graph3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 3)) P) :=
  truncated3_every_tilting_shiftEndomorphismGraph P hP

def paper_stalk_shift_bridge3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p : ℤ) (φ : (MaoLuExt.Truncated K 3)→ₐ[K](MaoLuExt.Truncated K 3)) :=
  twistedStalkRestrictedShiftIso p φ

def paper_central_restriction3 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M : LeftModule (constantAlgebra (R := K) (MaoLuExt.Truncated K 3))) (φ : (MaoLuExt.Truncated K 3)→ₐ[K](MaoLuExt.Truncated K 3)) :=
  scalarCentralBimoduleIso M φ

def paper_rank_one_model4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) P) :=
  truncated4_every_tilting_rankOneModel P hP

def paper_twisted_stalk4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) P) :=
  truncated4_every_tilting_twistedStalk P hP

def paper_shift_graph4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : DerivedBimodule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := K) (MaoLuExt.Truncated K 4)) P) :=
  truncated4_every_tilting_shiftEndomorphismGraph P hP

def paper_stalk_shift_bridge4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p : ℤ) (φ : (MaoLuExt.Truncated K 4)→ₐ[K](MaoLuExt.Truncated K 4)) :=
  twistedStalkRestrictedShiftIso p φ

def paper_central_restriction4 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M : LeftModule (constantAlgebra (R := K) (MaoLuExt.Truncated K 4))) (φ : (MaoLuExt.Truncated K 4)→ₐ[K](MaoLuExt.Truncated K 4)) :=
  scalarCentralBimoduleIso M φ

def characteristic2_rank_one_model3 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) P) :=
  truncated3_every_tilting_rankOneModel P hP

def characteristic2_twisted_stalk3 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) P) :=
  truncated3_every_tilting_twistedStalk P hP

def characteristic2_shift_graph3 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3)) P) :=
  truncated3_every_tilting_shiftEndomorphismGraph P hP

def characteristic2_stalk_shift_bridge3 (p : ℤ) (φ : (MaoLuExt.Truncated (ZMod 2) 3)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 3)) :=
  twistedStalkRestrictedShiftIso p φ

def characteristic2_central_restriction3 (M : LeftModule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 3))) (φ : (MaoLuExt.Truncated (ZMod 2) 3)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 3)) :=
  scalarCentralBimoduleIso M φ

def characteristic2_rank_one_model4 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) P) :=
  truncated4_every_tilting_rankOneModel P hP

def characteristic2_twisted_stalk4 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) P) :=
  truncated4_every_tilting_twistedStalk P hP

def characteristic2_shift_graph4 (P : DerivedBimodule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4)) P) :=
  truncated4_every_tilting_shiftEndomorphismGraph P hP

def characteristic2_stalk_shift_bridge4 (p : ℤ) (φ : (MaoLuExt.Truncated (ZMod 2) 4)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 4)) :=
  twistedStalkRestrictedShiftIso p φ

def characteristic2_central_restriction4 (M : LeftModule (constantAlgebra (R := (ZMod 2)) (MaoLuExt.Truncated (ZMod 2) 4))) (φ : (MaoLuExt.Truncated (ZMod 2) 4)→ₐ[(ZMod 2)](MaoLuExt.Truncated (ZMod 2) 4)) :=
  scalarCentralBimoduleIso M φ

def integer_stalk_shift_bridge3 (p : ℤ) (φ : (MaoLuExt.Truncated ℤ 3)→ₐ[ℤ](MaoLuExt.Truncated ℤ 3)) :=
  twistedStalkRestrictedShiftIso p φ

def integer_central_restriction3 (M : LeftModule (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 3))) (φ : (MaoLuExt.Truncated ℤ 3)→ₐ[ℤ](MaoLuExt.Truncated ℤ 3)) :=
  scalarCentralBimoduleIso M φ

def integer_stalk_shift_bridge4 (p : ℤ) (φ : (MaoLuExt.Truncated ℤ 4)→ₐ[ℤ](MaoLuExt.Truncated ℤ 4)) :=
  twistedStalkRestrictedShiftIso p φ

def integer_central_restriction4 (M : LeftModule (constantAlgebra (R := ℤ) (MaoLuExt.Truncated ℤ 4))) (φ : (MaoLuExt.Truncated ℤ 4)→ₐ[ℤ](MaoLuExt.Truncated ℤ 4)) :=
  scalarCentralBimoduleIso M φ

end
end MaoLuBimoduleNormalForms.Examples
