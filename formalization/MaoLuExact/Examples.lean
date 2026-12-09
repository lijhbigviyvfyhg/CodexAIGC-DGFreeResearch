import MaoLuExact.NonpositiveExactness

namespace MaoLuExact.Examples
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section

theorem rational_augmentation1_nonpositive (q : ℤ) (hq : q≤0) :
    QuasiIsoAt (diagonalAugmentation1 ℚ).hom q := diagonalAugmentation1_quasiIsoAt_nonpositive ℚ q hq
theorem rational_augmentation2_nonpositive (q : ℤ) (hq : q≤0) :
    QuasiIsoAt (diagonalAugmentation2 ℚ).hom q := diagonalAugmentation2_quasiIsoAt_nonpositive ℚ q hq
theorem integer_augmentation1_zero : QuasiIsoAt (diagonalAugmentation1 ℤ).hom 0 :=
  diagonalAugmentation1_quasiIsoAt_zero ℤ
theorem characteristic2_augmentation2_zero : QuasiIsoAt (diagonalAugmentation2 (ZMod 2)).hom 0 :=
  diagonalAugmentation2_quasiIsoAt_zero (ZMod 2)

theorem rational_h0_iso1 : IsIso (homologyMap (diagonalAugmentation1 ℚ).hom 0) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).1 (diagonalAugmentation1_quasiIsoAt_zero ℚ)
theorem rational_h0_iso2 : IsIso (homologyMap (diagonalAugmentation2 ℚ).hom 0) :=
  (quasiIsoAt_iff_isIso_homologyMap _ _).1 (diagonalAugmentation2_quasiIsoAt_zero ℚ)

def rational_projection1 := envelopingProjection (MaoLuDG.data1 ℚ)
def rational_projection2 := envelopingProjection (MaoLuDG.data2 ℚ)

theorem rational_zero_cycle_kernel1 (v : (diagonalCandidate1 ℚ).X.X 0)
    (hv : (diagonalCandidate1 ℚ).X.d 0 1 v=0) (hf : (diagonalAugmentation1 ℚ).hom.f 0 v=0) : v=0 :=
  diagonalAugmentation1_zero_cycle_kernel ℚ v hv hf
theorem rational_zero_cycle_kernel2 (v : (diagonalCandidate2 ℚ).X.X 0)
    (hv : (diagonalCandidate2 ℚ).X.d 0 1 v=0) (hf : (diagonalAugmentation2 ℚ).hom.f 0 v=0) : v=0 :=
  diagonalAugmentation2_zero_cycle_kernel ℚ v hv hf

theorem paper_augmentation1_nonpositive (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (q : ℤ) (hq : q≤0) : QuasiIsoAt (diagonalAugmentation1 K).hom q :=
  diagonalAugmentation1_quasiIsoAt_nonpositive K q hq
theorem paper_augmentation2_nonpositive (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (q : ℤ) (hq : q≤0) : QuasiIsoAt (diagonalAugmentation2 K).hom q :=
  diagonalAugmentation2_quasiIsoAt_nonpositive K q hq

theorem rational_positive_criterion1 : IsQuasiIso (diagonalAugmentation1 ℚ) ↔
    ∀ q : ℤ, 0<q → Mono (homologyMap (diagonalAugmentation1 ℚ).hom q) :=
  diagonalAugmentation1_quasiIso_iff_positive_mono ℚ
theorem rational_positive_criterion2 : IsQuasiIso (diagonalAugmentation2 ℚ) ↔
    ∀ q : ℤ, 0<q → Mono (homologyMap (diagonalAugmentation2 ℚ).hom q) :=
  diagonalAugmentation2_quasiIso_iff_positive_mono ℚ

end
end MaoLuExact.Examples
