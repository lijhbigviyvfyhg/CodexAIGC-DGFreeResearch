import MaoLuMinimalization.ConcreteModels

namespace MaoLuMinimalization.Examples
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting MaoLuExt MaoLuInvariants
noncomputable section
local instance (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

def rational_pivot1 := unitTwoTermCancellation (Truncated ℚ 3) 1

theorem rational_minimal1 : ∃ (L : CochainComplex (ModuleCat (Truncated ℚ 3)) ℤ) (r : ℤ→ℕ) (a : ∀ j : ℤ, Basis (Fin (r j)) (Truncated ℚ 3) (L.X j)), Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a (RingHom.ker (constant3 (k := ℚ)).toRingHom) ∧ Nonempty (HomotopyEquiv (twoTermComplex (Truncated ℚ 3) 1) L) := truncated3UnitMinimalModel ℚ

theorem rational_contractible1 : IsZero ((DerivedCategory.Q (C := ModuleCat (Truncated ℚ 3))).obj (twoTermComplex (Truncated ℚ 3) 1)) := unitTwoTerm_derived_isZero (Truncated ℚ 3) 1

theorem rational_negative1 : (DerivedCategory.Q (C := ModuleCat (Truncated ℚ 3))).map (truncatedTwoTermMap ℚ 3 (by decide))≠0 := truncatedTwoTerm_derivedMap_ne_zero ℚ 3 (by decide)

theorem rational_normal1 (p : ℤ) : ∃ q : ℤ, Nonempty ((DerivedCategory.Q (C := ModuleCat (Truncated ℚ 3))).obj (coordinateStalk (Truncated ℚ 3) p) ≅ (DerivedCategory.Q (C := ModuleCat (Truncated ℚ 3))).obj ((single (ModuleCat (Truncated ℚ 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated ℚ 3) (Truncated ℚ 3)))) := coordinateTruncated3DerivedNormalForm ℚ p

def rational_pivot2 := unitTwoTermCancellation (Truncated ℚ 4) 1

theorem rational_minimal2 : ∃ (L : CochainComplex (ModuleCat (Truncated ℚ 4)) ℤ) (r : ℤ→ℕ) (a : ∀ j : ℤ, Basis (Fin (r j)) (Truncated ℚ 4) (L.X j)), Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a (RingHom.ker (constant4 (k := ℚ)).toRingHom) ∧ Nonempty (HomotopyEquiv (twoTermComplex (Truncated ℚ 4) 1) L) := truncated4UnitMinimalModel ℚ

theorem rational_contractible2 : IsZero ((DerivedCategory.Q (C := ModuleCat (Truncated ℚ 4))).obj (twoTermComplex (Truncated ℚ 4) 1)) := unitTwoTerm_derived_isZero (Truncated ℚ 4) 1

theorem rational_negative2 : (DerivedCategory.Q (C := ModuleCat (Truncated ℚ 4))).map (truncatedTwoTermMap ℚ 4 (by decide))≠0 := truncatedTwoTerm_derivedMap_ne_zero ℚ 4 (by decide)

theorem rational_normal2 (p : ℤ) : ∃ q : ℤ, Nonempty ((DerivedCategory.Q (C := ModuleCat (Truncated ℚ 4))).obj (coordinateStalk (Truncated ℚ 4) p) ≅ (DerivedCategory.Q (C := ModuleCat (Truncated ℚ 4))).obj ((single (ModuleCat (Truncated ℚ 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated ℚ 4) (Truncated ℚ 4)))) := coordinateTruncated4DerivedNormalForm ℚ p

def paper_pivot1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := unitTwoTermCancellation (Truncated K 3) 1

theorem paper_minimal1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : ∃ (L : CochainComplex (ModuleCat (Truncated K 3)) ℤ) (r : ℤ→ℕ) (a : ∀ j : ℤ, Basis (Fin (r j)) (Truncated K 3) (L.X j)), Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a (RingHom.ker (constant3 (k := K)).toRingHom) ∧ Nonempty (HomotopyEquiv (twoTermComplex (Truncated K 3) 1) L) := truncated3UnitMinimalModel K

theorem paper_contractible1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : IsZero ((DerivedCategory.Q (C := ModuleCat (Truncated K 3))).obj (twoTermComplex (Truncated K 3) 1)) := unitTwoTerm_derived_isZero (Truncated K 3) 1

theorem paper_negative1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : (DerivedCategory.Q (C := ModuleCat (Truncated K 3))).map (truncatedTwoTermMap K 3 (by decide))≠0 := truncatedTwoTerm_derivedMap_ne_zero K 3 (by decide)

theorem paper_normal1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p : ℤ) : ∃ q : ℤ, Nonempty ((DerivedCategory.Q (C := ModuleCat (Truncated K 3))).obj (coordinateStalk (Truncated K 3) p) ≅ (DerivedCategory.Q (C := ModuleCat (Truncated K 3))).obj ((single (ModuleCat (Truncated K 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated K 3) (Truncated K 3)))) := coordinateTruncated3DerivedNormalForm K p

def paper_pivot2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := unitTwoTermCancellation (Truncated K 4) 1

theorem paper_minimal2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : ∃ (L : CochainComplex (ModuleCat (Truncated K 4)) ℤ) (r : ℤ→ℕ) (a : ∀ j : ℤ, Basis (Fin (r j)) (Truncated K 4) (L.X j)), Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a (RingHom.ker (constant4 (k := K)).toRingHom) ∧ Nonempty (HomotopyEquiv (twoTermComplex (Truncated K 4) 1) L) := truncated4UnitMinimalModel K

theorem paper_contractible2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : IsZero ((DerivedCategory.Q (C := ModuleCat (Truncated K 4))).obj (twoTermComplex (Truncated K 4) 1)) := unitTwoTerm_derived_isZero (Truncated K 4) 1

theorem paper_negative2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : (DerivedCategory.Q (C := ModuleCat (Truncated K 4))).map (truncatedTwoTermMap K 4 (by decide))≠0 := truncatedTwoTerm_derivedMap_ne_zero K 4 (by decide)

theorem paper_normal2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (p : ℤ) : ∃ q : ℤ, Nonempty ((DerivedCategory.Q (C := ModuleCat (Truncated K 4))).obj (coordinateStalk (Truncated K 4) p) ≅ (DerivedCategory.Q (C := ModuleCat (Truncated K 4))).obj ((single (ModuleCat (Truncated K 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated K 4) (Truncated K 4)))) := coordinateTruncated4DerivedNormalForm K p

def characteristic2_pivot1 := unitTwoTermCancellation (Truncated (ZMod 2) 3) 1

theorem characteristic2_minimal1 : ∃ (L : CochainComplex (ModuleCat (Truncated (ZMod 2) 3)) ℤ) (r : ℤ→ℕ) (a : ∀ j : ℤ, Basis (Fin (r j)) (Truncated (ZMod 2) 3) (L.X j)), Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a (RingHom.ker (constant3 (k := (ZMod 2))).toRingHom) ∧ Nonempty (HomotopyEquiv (twoTermComplex (Truncated (ZMod 2) 3) 1) L) := truncated3UnitMinimalModel (ZMod 2)

theorem characteristic2_contractible1 : IsZero ((DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 3))).obj (twoTermComplex (Truncated (ZMod 2) 3) 1)) := unitTwoTerm_derived_isZero (Truncated (ZMod 2) 3) 1

theorem characteristic2_negative1 : (DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 3))).map (truncatedTwoTermMap (ZMod 2) 3 (by decide))≠0 := truncatedTwoTerm_derivedMap_ne_zero (ZMod 2) 3 (by decide)

theorem characteristic2_normal1 (p : ℤ) : ∃ q : ℤ, Nonempty ((DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 3))).obj (coordinateStalk (Truncated (ZMod 2) 3) p) ≅ (DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 3))).obj ((single (ModuleCat (Truncated (ZMod 2) 3)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated (ZMod 2) 3) (Truncated (ZMod 2) 3)))) := coordinateTruncated3DerivedNormalForm (ZMod 2) p

def characteristic2_pivot2 := unitTwoTermCancellation (Truncated (ZMod 2) 4) 1

theorem characteristic2_minimal2 : ∃ (L : CochainComplex (ModuleCat (Truncated (ZMod 2) 4)) ℤ) (r : ℤ→ℕ) (a : ∀ j : ℤ, Basis (Fin (r j)) (Truncated (ZMod 2) 4) (L.X j)), Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a (RingHom.ker (constant4 (k := (ZMod 2))).toRingHom) ∧ Nonempty (HomotopyEquiv (twoTermComplex (Truncated (ZMod 2) 4) 1) L) := truncated4UnitMinimalModel (ZMod 2)

theorem characteristic2_contractible2 : IsZero ((DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 4))).obj (twoTermComplex (Truncated (ZMod 2) 4) 1)) := unitTwoTerm_derived_isZero (Truncated (ZMod 2) 4) 1

theorem characteristic2_negative2 : (DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 4))).map (truncatedTwoTermMap (ZMod 2) 4 (by decide))≠0 := truncatedTwoTerm_derivedMap_ne_zero (ZMod 2) 4 (by decide)

theorem characteristic2_normal2 (p : ℤ) : ∃ q : ℤ, Nonempty ((DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 4))).obj (coordinateStalk (Truncated (ZMod 2) 4) p) ≅ (DerivedCategory.Q (C := ModuleCat (Truncated (ZMod 2) 4))).obj ((single (ModuleCat (Truncated (ZMod 2) 4)) (ComplexShape.up ℤ) q).obj (ModuleCat.of (Truncated (ZMod 2) 4) (Truncated (ZMod 2) 4)))) := coordinateTruncated4DerivedNormalForm (ZMod 2) p

def integer_pivot1 := unitTwoTermCancellation (Truncated ℤ 3) 1

def integer_basis1 := unitTwoTermReducedBasis (Truncated ℤ 3) 1 0

theorem integer_contractible1 : IsZero ((DerivedCategory.Q (C := ModuleCat (Truncated ℤ 3))).obj (twoTermComplex (Truncated ℤ 3) 1)) := unitTwoTerm_derived_isZero (Truncated ℤ 3) 1

theorem integer_negative1 : (DerivedCategory.Q (C := ModuleCat (Truncated ℤ 3))).map (truncatedTwoTermMap ℤ 3 (by decide))≠0 := truncatedTwoTerm_derivedMap_ne_zero ℤ 3 (by decide)

def integer_normal1 (p : ℤ) := coordinateDerivedStalkIso (Truncated ℤ 3) p

def integer_pivot2 := unitTwoTermCancellation (Truncated ℤ 4) 1

def integer_basis2 := unitTwoTermReducedBasis (Truncated ℤ 4) 1 0

theorem integer_contractible2 : IsZero ((DerivedCategory.Q (C := ModuleCat (Truncated ℤ 4))).obj (twoTermComplex (Truncated ℤ 4) 1)) := unitTwoTerm_derived_isZero (Truncated ℤ 4) 1

theorem integer_negative2 : (DerivedCategory.Q (C := ModuleCat (Truncated ℤ 4))).map (truncatedTwoTermMap ℤ 4 (by decide))≠0 := truncatedTwoTerm_derivedMap_ne_zero ℤ 4 (by decide)

def integer_normal2 (p : ℤ) := coordinateDerivedStalkIso (Truncated ℤ 4) p


end
end MaoLuMinimalization.Examples
