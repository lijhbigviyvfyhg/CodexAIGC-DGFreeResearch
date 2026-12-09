import MaoLuFreeDiagonal.A2Homotopy

namespace MaoLuFreeDiagonal.Examples
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt
noncomputable section

theorem rational_raw_boundary_injective : Function.Injective (rawBoundary (R:=ℚ)) := rawBoundary_injective

theorem rational_native_kernel1 (q : ℤ)
    (x : (enveloping (dgAlgebra (data1 ℚ)) (dgAlgebra (data1 ℚ))).X.X q) :
    (multiplication (dgAlgebra (data1 ℚ))).f q x=0 ↔
      ∃ v : Fin 3 → (enveloping (dgAlgebra (data1 ℚ)) (dgAlgebra (data1 ℚ))).X.X (q-1),
        nativeSignedBoundary (data1 ℚ) (q-1) q (by omega) v=x :=
  native_signed_boundary_exact (data1 ℚ) q x

theorem rational_native_kernel2 (q : ℤ) (x : (E2 ℚ).X.X q) :
    (multiplication (A2 ℚ)).f q x=0 ↔
      ∃ v : Fin 3 → (E2 ℚ).X.X (q-1), nativeSignedBoundary (data2 ℚ) (q-1) q (by omega) v=x :=
  native_signed_boundary_exact (data2 ℚ) q x

def rational_a2_contraction := a2Contraction ℚ
def rational_a2_homotopy_equiv := a2HomotopyEquiv ℚ
theorem rational_a2_augmentation_quasiIso : IsQuasiIso (diagonalAugmentation2 ℚ) :=
  diagonalAugmentation2_quasiIso ℚ
theorem integer_a2_augmentation_quasiIso : IsQuasiIso (diagonalAugmentation2 ℤ) :=
  diagonalAugmentation2_quasiIso ℤ
theorem characteristic2_a2_augmentation_quasiIso : IsQuasiIso (diagonalAugmentation2 (ZMod 2)) :=
  diagonalAugmentation2_quasiIso (ZMod 2)
def rational_a2_diagonal_resolution := a2DiagonalResolution ℚ
def rational_a2_inverse_dual_iso := a2InverseDualIso ℚ

theorem rational_a2_homology_isIso (q : ℤ) : IsIso (homologyMap (diagonalAugmentation2 ℚ).hom q) := by
  haveI : QuasiIso (diagonalAugmentation2 ℚ).hom := diagonalAugmentation2_quasiIso ℚ
  infer_instance

theorem paper_a2_augmentation_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    IsQuasiIso (diagonalAugmentation2 K) := diagonalAugmentation2_quasiIso K
def paper_a2_diagonal_resolution (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := a2DiagonalResolution K
def paper_a2_inverse_dual_iso (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := a2InverseDualIso K

end
end MaoLuFreeDiagonal.Examples
