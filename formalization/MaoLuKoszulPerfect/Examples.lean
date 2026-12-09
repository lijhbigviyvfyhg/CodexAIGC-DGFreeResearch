import MaoLuKoszulPerfect.PaperFullFaithful
namespace MaoLuKoszulPerfect.Examples
open DGAlgebra MaoLuBimod MaoLuDG MaoLuExt MaoLuKoszulBimodules
open CochainComplex.HomComplex
noncomputable section
def rational_doubleFunctor1  :=
  doubleHomDGFunctor (koszulBimodule1 ℚ)

def rational_dgNaturalUnit1  :=
  bidualDGTransformation (koszulBimodule1 ℚ)

def rational_homogeneousNaturalUnit1 (N N' : LeftModule (dgAlgebra (data1 ℚ))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  bidualEvaluation_homogeneous_naturality (koszulBimodule1 ℚ) f

def rational_shiftNaturalUnit1 (N : LeftModule (dgAlgebra (data1 ℚ))) (n : ℤ)  :=
  (bidualDGTransformation (koszulBimodule1 ℚ)).shift_naturality N n

def rational_compactUnit1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedUnitCompact1_isIso ℚ X hX

def rational_perfectFullyFaithful1  :=
  koszulPerfectFullyFaithful1 ℚ

def rational_compactHomBijective1 (X Y : Derived (dgAlgebra (data1 ℚ))) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  koszulHomCompact_bijective1 ℚ X Y hY

def rational_compactImageCounit1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedCounitCompactImage1_isIso ℚ X hX

def rational_doubleFunctor2  :=
  doubleHomDGFunctor (koszulBimodule2 ℚ)

def rational_dgNaturalUnit2  :=
  bidualDGTransformation (koszulBimodule2 ℚ)

def rational_homogeneousNaturalUnit2 (N N' : LeftModule (dgAlgebra (data2 ℚ))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  bidualEvaluation_homogeneous_naturality (koszulBimodule2 ℚ) f

def rational_shiftNaturalUnit2 (N : LeftModule (dgAlgebra (data2 ℚ))) (n : ℤ)  :=
  (bidualDGTransformation (koszulBimodule2 ℚ)).shift_naturality N n

def rational_compactUnit2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedUnitCompact2_isIso ℚ X hX

def rational_perfectFullyFaithful2  :=
  koszulPerfectFullyFaithful2 ℚ

def rational_compactHomBijective2 (X Y : Derived (dgAlgebra (data2 ℚ))) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  koszulHomCompact_bijective2 ℚ X Y hY

def rational_compactImageCounit2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedCounitCompactImage2_isIso ℚ X hX

def paper_doubleFunctor1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  doubleHomDGFunctor (koszulBimodule1 K)

def paper_dgNaturalUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  bidualDGTransformation (koszulBimodule1 K)

def paper_homogeneousNaturalUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N N' : LeftModule (dgAlgebra (data1 K))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  bidualEvaluation_homogeneous_naturality (koszulBimodule1 K) f

def paper_shiftNaturalUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : LeftModule (dgAlgebra (data1 K))) (n : ℤ)  :=
  (bidualDGTransformation (koszulBimodule1 K)).shift_naturality N n

def paper_compactUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedUnitCompact1_isIso K X hX

def paper_perfectFullyFaithful1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulPerfectFullyFaithful1 K

def paper_compactHomBijective1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X Y : Derived (dgAlgebra (data1 K))) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  koszulHomCompact_bijective1 K X Y hY

def paper_compactImageCounit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedCounitCompactImage1_isIso K X hX

def paper_doubleFunctor2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  doubleHomDGFunctor (koszulBimodule2 K)

def paper_dgNaturalUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  bidualDGTransformation (koszulBimodule2 K)

def paper_homogeneousNaturalUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N N' : LeftModule (dgAlgebra (data2 K))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  bidualEvaluation_homogeneous_naturality (koszulBimodule2 K) f

def paper_shiftNaturalUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (N : LeftModule (dgAlgebra (data2 K))) (n : ℤ)  :=
  (bidualDGTransformation (koszulBimodule2 K)).shift_naturality N n

def paper_compactUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedUnitCompact2_isIso K X hX

def paper_perfectFullyFaithful2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulPerfectFullyFaithful2 K

def paper_compactHomBijective2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X Y : Derived (dgAlgebra (data2 K))) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  koszulHomCompact_bijective2 K X Y hY

def paper_compactImageCounit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedCounitCompactImage2_isIso K X hX

def characteristic2_doubleFunctor1  :=
  doubleHomDGFunctor (koszulBimodule1 (ZMod 2))

def characteristic2_dgNaturalUnit1  :=
  bidualDGTransformation (koszulBimodule1 (ZMod 2))

def characteristic2_homogeneousNaturalUnit1 (N N' : LeftModule (dgAlgebra (data1 (ZMod 2)))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  bidualEvaluation_homogeneous_naturality (koszulBimodule1 (ZMod 2)) f

def characteristic2_shiftNaturalUnit1 (N : LeftModule (dgAlgebra (data1 (ZMod 2)))) (n : ℤ)  :=
  (bidualDGTransformation (koszulBimodule1 (ZMod 2))).shift_naturality N n

def characteristic2_compactUnit1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedUnitCompact1_isIso (ZMod 2) X hX

def characteristic2_perfectFullyFaithful1  :=
  koszulPerfectFullyFaithful1 (ZMod 2)

def characteristic2_compactHomBijective1 (X Y : Derived (dgAlgebra (data1 (ZMod 2)))) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  koszulHomCompact_bijective1 (ZMod 2) X Y hY

def characteristic2_compactImageCounit1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedCounitCompactImage1_isIso (ZMod 2) X hX

def characteristic2_doubleFunctor2  :=
  doubleHomDGFunctor (koszulBimodule2 (ZMod 2))

def characteristic2_dgNaturalUnit2  :=
  bidualDGTransformation (koszulBimodule2 (ZMod 2))

def characteristic2_homogeneousNaturalUnit2 (N N' : LeftModule (dgAlgebra (data2 (ZMod 2)))) (n : ℤ) (f : aLinearCochains N N' n)  :=
  bidualEvaluation_homogeneous_naturality (koszulBimodule2 (ZMod 2)) f

def characteristic2_shiftNaturalUnit2 (N : LeftModule (dgAlgebra (data2 (ZMod 2)))) (n : ℤ)  :=
  (bidualDGTransformation (koszulBimodule2 (ZMod 2))).shift_naturality N n

def characteristic2_compactUnit2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedUnitCompact2_isIso (ZMod 2) X hX

def characteristic2_perfectFullyFaithful2  :=
  koszulPerfectFullyFaithful2 (ZMod 2)

def characteristic2_compactHomBijective2 (X Y : Derived (dgAlgebra (data2 (ZMod 2)))) (hY : MaoLuCompact.IsCompact.{1,1,0} Y)  :=
  koszulHomCompact_bijective2 (ZMod 2) X Y hY

def characteristic2_compactImageCounit2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulDerivedCounitCompactImage2_isIso (ZMod 2) X hX

end
end MaoLuKoszulPerfect.Examples
