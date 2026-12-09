import MaoLuA1Diagonal.TailCancellation

namespace MaoLuA1Diagonal.Examples
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
noncomputable section

def rational_b_contraction := q1Contraction ℚ
def integer_b_contraction := q1Contraction ℤ
def characteristic2_b_contraction := q1Contraction (ZMod 2)
def rational_universal_contraction := u1Contraction ℚ
def rational_minimal_inclusion_equivalence := a1InclusionHomotopyEquiv ℚ

theorem rational_a1_augmentation_quasiIso : IsQuasiIso (diagonalAugmentation1 ℚ) :=
  diagonalAugmentation1_quasiIso ℚ
theorem integer_a1_augmentation_quasiIso : IsQuasiIso (diagonalAugmentation1 ℤ) :=
  diagonalAugmentation1_quasiIso ℤ
theorem characteristic2_a1_augmentation_quasiIso : IsQuasiIso (diagonalAugmentation1 (ZMod 2)) :=
  diagonalAugmentation1_quasiIso (ZMod 2)
def rational_a1_diagonal_resolution := a1DiagonalResolution ℚ
def rational_a1_inverse_dual_iso := a1InverseDualIso ℚ

theorem rational_a1_homology_isIso (q : ℤ) : IsIso (homologyMap (diagonalAugmentation1 ℚ).hom q) := by
  haveI : QuasiIso (diagonalAugmentation1 ℚ).hom := diagonalAugmentation1_quasiIso ℚ
  infer_instance

theorem paper_a1_augmentation_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    IsQuasiIso (diagonalAugmentation1 K) := diagonalAugmentation1_quasiIso K
def paper_a1_diagonal_resolution (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := a1DiagonalResolution K
def paper_a1_inverse_dual_iso (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := a1InverseDualIso K

theorem both_diagonal_augmentations (R : Type) [CommRing R] :
    IsQuasiIso (diagonalAugmentation1 R) ∧ IsQuasiIso (diagonalAugmentation2 R) :=
  ⟨diagonalAugmentation1_quasiIso R,MaoLuFreeDiagonal.diagonalAugmentation2_quasiIso R⟩

theorem both_diagonal_homology_isIso (R : Type) [CommRing R] (q : ℤ) :
    IsIso (homologyMap (diagonalAugmentation1 R).hom q) ∧
      IsIso (homologyMap (diagonalAugmentation2 R).hom q) := by
  haveI : QuasiIso (diagonalAugmentation1 R).hom := diagonalAugmentation1_quasiIso R
  haveI : QuasiIso (diagonalAugmentation2 R).hom := MaoLuFreeDiagonal.diagonalAugmentation2_quasiIso R
  exact ⟨inferInstance,inferInstance⟩

end
end MaoLuA1Diagonal.Examples
