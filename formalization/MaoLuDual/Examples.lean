import MaoLuDual.ResolutionComparison
import MaoLuDual.SplitAugmentation
import MaoLuBimod

namespace MaoLuDual.Examples
open CategoryTheory HomologicalComplex MaoLuBimod DGAlgebra
noncomputable section

abbrev A1 (R : Type) [CommRing R] := MaoLuBimod.Examples.A1 R
abbrev A2 (R : Type) [CommRing R] := MaoLuBimod.Examples.A2 R

def rational_inverse_dual1 := inverseDualModule (A1 ℚ)
def rational_inverse_dual2 := inverseDualModule (A2 ℚ)
def rational_derived_inverse_dual1 := inverseDualRightDerived (A1 ℚ)
def rational_derived_inverse_dual2 := inverseDualRightDerived (A2 ℚ)

def rational_finite_model1 := diagonalCandidate1 ℚ
def rational_finite_model2 := diagonalCandidate2 ℚ

theorem rational_finite_model1_projective : IsKProjective (diagonalCandidate1 ℚ) :=
  diagonalCandidate1_isKProjective ℚ
theorem rational_finite_model2_projective : IsKProjective (diagonalCandidate2 ℚ) :=
  diagonalCandidate2_isKProjective ℚ
theorem integer_finite_model1_projective : IsKProjective (diagonalCandidate1 ℤ) :=
  diagonalCandidate1_isKProjective ℤ
theorem characteristic2_finite_model2_projective : IsKProjective (diagonalCandidate2 (ZMod 2)) :=
  diagonalCandidate2_isKProjective (ZMod 2)

def rational_finite_augmentation1 := diagonalAugmentation1 ℚ
def rational_finite_augmentation2 := diagonalAugmentation2 ℚ

theorem rational_finite_augmentation1_epi (q : ℤ) :
    Epi (homologyMap (diagonalAugmentation1 ℚ).hom q) := diagonalAugmentation1_homology_epi ℚ q
theorem rational_finite_augmentation2_epi (q : ℤ) :
    Epi (homologyMap (diagonalAugmentation2 ℚ).hom q) := diagonalAugmentation2_homology_epi ℚ q

def rational_finite_right_dual1 :=
  homRightModule (Bimod.regular (enveloping (A1 ℚ) (A1 ℚ))) (diagonalCandidate1 ℚ)
def rational_finite_right_dual2 :=
  homRightModule (Bimod.regular (enveloping (A2 ℚ) (A2 ℚ))) (diagonalCandidate2 ℚ)

def rational_dual_comparison1 :=
  homRightPrecomp (Bimod.regular (enveloping (A1 ℚ) (A1 ℚ))) (diagonalAugmentation1 ℚ)
def rational_dual_comparison2 :=
  homRightPrecomp (Bimod.regular (enveloping (A2 ℚ) (A2 ℚ))) (diagonalAugmentation2 ℚ)

local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
def rational_inverse_dual_underlying1 := inverseDualUnderlyingIso (A1 ℚ)
def rational_inverse_dual_underlying2 := inverseDualUnderlyingIso (A2 ℚ)

theorem paper_finite_model1_projective (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    IsKProjective (diagonalCandidate1 k) := diagonalCandidate1_isKProjective k
theorem paper_finite_model2_projective (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    IsKProjective (diagonalCandidate2 k) := diagonalCandidate2_isKProjective k
theorem paper_augmentation1_epi (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (q : ℤ) :
    Epi (homologyMap (diagonalAugmentation1 k).hom q) := diagonalAugmentation1_homology_epi k q
theorem paper_augmentation2_epi (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (q : ℤ) :
    Epi (homologyMap (diagonalAugmentation2 k).hom q) := diagonalAugmentation2_homology_epi k q

end
end MaoLuDual.Examples
