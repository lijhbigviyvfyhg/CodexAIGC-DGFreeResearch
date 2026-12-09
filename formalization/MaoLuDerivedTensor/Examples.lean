import MaoLuDerivedTensor.DerivedPicard
import MaoLuCompact

namespace MaoLuDerivedTensor.Examples
open CategoryTheory MonoidalCategory DGAlgebra
noncomputable section

def rational_DPic1_group : Group (DPic (MaoLuA1Diagonal.A1 ℚ)) := derivedPicardGroup _
def rational_DPic2_group : Group (DPic (MaoLuFreeDiagonal.A2 ℚ)) := derivedPicardGroup _

def rational_derived_comparison1 := flatBimoduleDerivedEquivalence (MaoLuA1Diagonal.A1 ℚ)
def rational_derived_comparison2 := flatBimoduleDerivedEquivalence (MaoLuFreeDiagonal.A2 ℚ)

def rational_derived_tensor1 (M N : Bimod (MaoLuA1Diagonal.A1 ℚ) (MaoLuA1Diagonal.A1 ℚ)) :=
  derivedTensorResolutionIso (MaoLuA1Diagonal.A1 ℚ) M N
def rational_derived_tensor2 (M N : Bimod (MaoLuFreeDiagonal.A2 ℚ) (MaoLuFreeDiagonal.A2 ℚ)) :=
  derivedTensorResolutionIso (MaoLuFreeDiagonal.A2 ℚ) M N

theorem rational_resolution_flat1 (M : Bimod (MaoLuA1Diagonal.A1 ℚ) (MaoLuA1Diagonal.A1 ℚ)) :
    IsBimoduleKFlat (MaoLuBimod.bimoduleResolutionSource M) := bimoduleResolution_kFlat M
theorem rational_resolution_flat2 (M : Bimod (MaoLuFreeDiagonal.A2 ℚ) (MaoLuFreeDiagonal.A2 ℚ)) :
    IsBimoduleKFlat (MaoLuBimod.bimoduleResolutionSource M) := bimoduleResolution_kFlat M

def paper_DPic1_group (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    Group (DPic (MaoLuA1Diagonal.A1 K)) := derivedPicardGroup _
def paper_DPic2_group (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    Group (DPic (MaoLuFreeDiagonal.A2 K)) := derivedPicardGroup _

def paper_tensor_unit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  derivedTensorUnitIso (MaoLuA1Diagonal.A1 K)
def paper_tensor_unit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  derivedTensorUnitIso (MaoLuFreeDiagonal.A2 K)

theorem paper_diagonal_tilting1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    IsTwoSidedTilting (MaoLuA1Diagonal.A1 K) ((MaoLuBimod.toDerivedBimodule _ _).obj
      (Bimod.regular (MaoLuA1Diagonal.A1 K))) := by
  apply (derivedPicard_iff_tilting _ _).1
  rw [← derivedPicard_unit_diagonal]
  exact Units.isUnit (1 : DPic (MaoLuA1Diagonal.A1 K))

theorem paper_diagonal_tilting2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    IsTwoSidedTilting (MaoLuFreeDiagonal.A2 K) ((MaoLuBimod.toDerivedBimodule _ _).obj
      (Bimod.regular (MaoLuFreeDiagonal.A2 K))) := by
  apply (derivedPicard_iff_tilting _ _).1
  rw [← derivedPicard_unit_diagonal]
  exact Units.isUnit (1 : DPic (MaoLuFreeDiagonal.A2 K))

end
end MaoLuDerivedTensor.Examples
