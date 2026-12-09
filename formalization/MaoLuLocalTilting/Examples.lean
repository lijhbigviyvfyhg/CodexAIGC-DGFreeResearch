import MaoLuLocalTilting.ConcreteCalls

namespace MaoLuLocalTilting.Examples
open CategoryTheory HomologicalComplex MaoLuExt MaoLuInvariants
noncomputable section

theorem rational_socle1 : truncatedSocle ℚ 3≠0 := truncatedSocle_ne_zero ℚ 3 (by decide)

theorem rational_root_d1 : (twoTermComplex (Truncated ℚ 3) (root ℚ 3)).d 0 1≠0 := twoTerm_differential_ne_zero (Truncated ℚ 3) _ (truncatedRoot_ne_zero ℚ 3 (by decide))

theorem rational_negative1 : (HomotopyCategory.quotient (ModuleCat (Truncated ℚ 3)) (ComplexShape.up ℤ)).map (truncatedTwoTermMap ℚ 3 (by decide))≠0 := truncatedTwoTermMap_class_ne_zero ℚ 3 (by decide)

def rational_shifted1 (p : ℤ) := coordinateShiftedFreeIso (Truncated ℚ 3) p

theorem rational_normal1 (p : ℤ) : ∃ q : ℤ, Nonempty (coordinateStalk (Truncated ℚ 3) p ≅ (single (ModuleCat (Truncated ℚ 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated ℚ 3) (Truncated ℚ 3))) := coordinateTruncated3NormalForm ℚ p

theorem rational_socle2 : truncatedSocle ℚ 4≠0 := truncatedSocle_ne_zero ℚ 4 (by decide)

theorem rational_root_d2 : (twoTermComplex (Truncated ℚ 4) (root ℚ 4)).d 0 1≠0 := twoTerm_differential_ne_zero (Truncated ℚ 4) _ (truncatedRoot_ne_zero ℚ 4 (by decide))

theorem rational_negative2 : (HomotopyCategory.quotient (ModuleCat (Truncated ℚ 4)) (ComplexShape.up ℤ)).map (truncatedTwoTermMap ℚ 4 (by decide))≠0 := truncatedTwoTermMap_class_ne_zero ℚ 4 (by decide)

def rational_shifted2 (p : ℤ) := coordinateShiftedFreeIso (Truncated ℚ 4) p

theorem rational_normal2 (p : ℤ) : ∃ q : ℤ, Nonempty (coordinateStalk (Truncated ℚ 4) p ≅ (single (ModuleCat (Truncated ℚ 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated ℚ 4) (Truncated ℚ 4))) := coordinateTruncated4NormalForm ℚ p

theorem paper_socle1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : truncatedSocle K 3≠0 := truncatedSocle_ne_zero K 3 (by decide)

theorem paper_root_d1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : (twoTermComplex (Truncated K 3) (root K 3)).d 0 1≠0 := twoTerm_differential_ne_zero (Truncated K 3) _ (truncatedRoot_ne_zero K 3 (by decide))

theorem paper_negative1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : (HomotopyCategory.quotient (ModuleCat (Truncated K 3)) (ComplexShape.up ℤ)).map (truncatedTwoTermMap K 3 (by decide))≠0 := truncatedTwoTermMap_class_ne_zero K 3 (by decide)

def paper_shifted1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p : ℤ) := coordinateShiftedFreeIso (Truncated K 3) p

theorem paper_normal1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p : ℤ) : ∃ q : ℤ, Nonempty (coordinateStalk (Truncated K 3) p ≅ (single (ModuleCat (Truncated K 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated K 3) (Truncated K 3))) := coordinateTruncated3NormalForm K p

theorem paper_socle2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : truncatedSocle K 4≠0 := truncatedSocle_ne_zero K 4 (by decide)

theorem paper_root_d2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : (twoTermComplex (Truncated K 4) (root K 4)).d 0 1≠0 := twoTerm_differential_ne_zero (Truncated K 4) _ (truncatedRoot_ne_zero K 4 (by decide))

theorem paper_negative2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : (HomotopyCategory.quotient (ModuleCat (Truncated K 4)) (ComplexShape.up ℤ)).map (truncatedTwoTermMap K 4 (by decide))≠0 := truncatedTwoTermMap_class_ne_zero K 4 (by decide)

def paper_shifted2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p : ℤ) := coordinateShiftedFreeIso (Truncated K 4) p

theorem paper_normal2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p : ℤ) : ∃ q : ℤ, Nonempty (coordinateStalk (Truncated K 4) p ≅ (single (ModuleCat (Truncated K 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated K 4) (Truncated K 4))) := coordinateTruncated4NormalForm K p

theorem characteristic2_socle1 : truncatedSocle (ZMod 2) 3≠0 := truncatedSocle_ne_zero (ZMod 2) 3 (by decide)

theorem characteristic2_root_d1 : (twoTermComplex (Truncated (ZMod 2) 3) (root (ZMod 2) 3)).d 0 1≠0 := twoTerm_differential_ne_zero (Truncated (ZMod 2) 3) _ (truncatedRoot_ne_zero (ZMod 2) 3 (by decide))

theorem characteristic2_negative1 : (HomotopyCategory.quotient (ModuleCat (Truncated (ZMod 2) 3)) (ComplexShape.up ℤ)).map (truncatedTwoTermMap (ZMod 2) 3 (by decide))≠0 := truncatedTwoTermMap_class_ne_zero (ZMod 2) 3 (by decide)

def characteristic2_shifted1 (p : ℤ) := coordinateShiftedFreeIso (Truncated (ZMod 2) 3) p

theorem characteristic2_normal1 (p : ℤ) : ∃ q : ℤ, Nonempty (coordinateStalk (Truncated (ZMod 2) 3) p ≅ (single (ModuleCat (Truncated (ZMod 2) 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated (ZMod 2) 3) (Truncated (ZMod 2) 3))) := coordinateTruncated3NormalForm (ZMod 2) p

theorem characteristic2_socle2 : truncatedSocle (ZMod 2) 4≠0 := truncatedSocle_ne_zero (ZMod 2) 4 (by decide)

theorem characteristic2_root_d2 : (twoTermComplex (Truncated (ZMod 2) 4) (root (ZMod 2) 4)).d 0 1≠0 := twoTerm_differential_ne_zero (Truncated (ZMod 2) 4) _ (truncatedRoot_ne_zero (ZMod 2) 4 (by decide))

theorem characteristic2_negative2 : (HomotopyCategory.quotient (ModuleCat (Truncated (ZMod 2) 4)) (ComplexShape.up ℤ)).map (truncatedTwoTermMap (ZMod 2) 4 (by decide))≠0 := truncatedTwoTermMap_class_ne_zero (ZMod 2) 4 (by decide)

def characteristic2_shifted2 (p : ℤ) := coordinateShiftedFreeIso (Truncated (ZMod 2) 4) p

theorem characteristic2_normal2 (p : ℤ) : ∃ q : ℤ, Nonempty (coordinateStalk (Truncated (ZMod 2) 4) p ≅ (single (ModuleCat (Truncated (ZMod 2) 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated (ZMod 2) 4) (Truncated (ZMod 2) 4))) := coordinateTruncated4NormalForm (ZMod 2) p

theorem integer_socle1 : truncatedSocle ℤ 3≠0 := truncatedSocle_ne_zero ℤ 3 (by decide)

theorem integer_root_d1 : (twoTermComplex (Truncated ℤ 3) (root ℤ 3)).d 0 1≠0 := twoTerm_differential_ne_zero (Truncated ℤ 3) _ (truncatedRoot_ne_zero ℤ 3 (by decide))

theorem integer_negative1 : (HomotopyCategory.quotient (ModuleCat (Truncated ℤ 3)) (ComplexShape.up ℤ)).map (truncatedTwoTermMap ℤ 3 (by decide))≠0 := truncatedTwoTermMap_class_ne_zero ℤ 3 (by decide)

def integer_shifted1 (p : ℤ) := coordinateShiftedFreeIso (Truncated ℤ 3) p

theorem integer_normal1 (p : ℤ) : ∃ q : ℤ, Nonempty (coordinateStalk (Truncated ℤ 3) p ≅ (single (ModuleCat (Truncated ℤ 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated ℤ 3) (Truncated ℤ 3))) := coordinateFiniteNormalForm (Truncated ℤ 3) p

theorem integer_socle2 : truncatedSocle ℤ 4≠0 := truncatedSocle_ne_zero ℤ 4 (by decide)

theorem integer_root_d2 : (twoTermComplex (Truncated ℤ 4) (root ℤ 4)).d 0 1≠0 := twoTerm_differential_ne_zero (Truncated ℤ 4) _ (truncatedRoot_ne_zero ℤ 4 (by decide))

theorem integer_negative2 : (HomotopyCategory.quotient (ModuleCat (Truncated ℤ 4)) (ComplexShape.up ℤ)).map (truncatedTwoTermMap ℤ 4 (by decide))≠0 := truncatedTwoTermMap_class_ne_zero ℤ 4 (by decide)

def integer_shifted2 (p : ℤ) := coordinateShiftedFreeIso (Truncated ℤ 4) p

theorem integer_normal2 (p : ℤ) : ∃ q : ℤ, Nonempty (coordinateStalk (Truncated ℤ 4) p ≅ (single (ModuleCat (Truncated ℤ 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated ℤ 4) (Truncated ℤ 4))) := coordinateFiniteNormalForm (Truncated ℤ 4) p


end
end MaoLuLocalTilting.Examples
