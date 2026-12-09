import MaoLuCY.InverseDualCriterion
import MaoLuBimod

namespace MaoLuCY.Examples
open CategoryTheory MaoLuBimod MaoLuDual DGAlgebra
noncomputable section

abbrev algebra1 (R : Type) [CommRing R] := MaoLuExt.dgAlgebra (MaoLuDG.data1 R)
abbrev algebra2 (R : Type) [CommRing R] := MaoLuExt.dgAlgebra (MaoLuDG.data2 R)

def rational_enveloping_flip1 := envelopingFlip (algebra1 ℚ)
def rational_enveloping_flip2 := envelopingFlip (algebra2 ℚ)
def rational_right_diagonal1 := diagonalRight (algebra1 ℚ)
def rational_right_diagonal2 := diagonalRight (algebra2 ℚ)
def rational_finite_dual_complex1 := pairDualComplexIso (algebra1 ℚ) (paperMaurerPair1 ℚ)
def rational_finite_dual_complex2 := tripleDualComplexIso (algebra2 ℚ) (paperMaurerTriple2 ℚ)
def rational_finite_right_dual_iso1 := pairDualModuleIso (algebra1 ℚ) (paperMaurerPair1 ℚ)
def rational_finite_right_dual_iso2 := tripleDualModuleIso (algebra2 ℚ) (paperMaurerTriple2 ℚ)
def integer_finite_right_dual_iso1 := pairDualModuleIso (algebra1 ℤ) (paperMaurerPair1 ℤ)
def characteristic2_finite_right_dual_iso2 := tripleDualModuleIso (algebra2 (ZMod 2)) (paperMaurerTriple2 (ZMod 2))

def paper_finite_right_dual_iso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  pairDualModuleIso (algebra1 K) (paperMaurerPair1 K)
def paper_finite_right_dual_iso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  tripleDualModuleIso (algebra2 K) (paperMaurerTriple2 K)

/-- This is a conditional specialization: the augmentation exactness hypothesis is still required. -/
def rational_inverse_dual_iso1_of_quasiIso (h : IsQuasiIso (diagonalAugmentation1 ℚ)) :
    inverseDualRightDerived (algebra1 ℚ) ≅ diagonalRightDerived (algebra1 ℚ) :=
  inverseDualPairIsoOfQuasiIso (algebra1 ℚ) (paperMaurerPair1 ℚ) h

def rational_inverse_dual_iso2_of_quasiIso (h : IsQuasiIso (diagonalAugmentation2 ℚ)) :
    inverseDualRightDerived (algebra2 ℚ) ≅ diagonalRightDerived (algebra2 ℚ) :=
  inverseDualTripleIsoOfQuasiIso (algebra2 ℚ) (paperMaurerTriple2 ℚ) h

theorem rational_augmentation1_exactness_criterion : IsQuasiIso (diagonalAugmentation1 ℚ) ↔
    ∀ q : ℤ, Mono (HomologicalComplex.homologyMap (diagonalAugmentation1 ℚ).hom q) :=
  diagonalFiniteAugmentation3_quasiIso_iff_mono (algebra1 ℚ) (paperMaurerPair1 ℚ)

theorem rational_augmentation2_exactness_criterion : IsQuasiIso (diagonalAugmentation2 ℚ) ↔
    ∀ q : ℤ, Mono (HomologicalComplex.homologyMap (diagonalAugmentation2 ℚ).hom q) :=
  diagonalFiniteAugmentation4_quasiIso_iff_mono (algebra2 ℚ) (paperMaurerTriple2 ℚ)

end
end MaoLuCY.Examples
