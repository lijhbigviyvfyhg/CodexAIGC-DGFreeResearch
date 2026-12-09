import MaoLuExt.EndCohomology

namespace MaoLuExt.Examples
open MaoLuDG MaoLuResolution DGAlgebra
noncomputable section

def rational_endDG1 := endDG1 ℚ
def rational_endDG2 := endDG2 ℚ
def rational_ext1 : Truncated ℚ 3 ≃ₐ[ℚ] ExtZero (data1 ℚ) := extPresentation1 ℚ
def rational_ext2 : Truncated ℚ 4 ≃ₐ[ℚ] ExtZero (data2 ℚ) := extPresentation2 ℚ
-- Infer the scalar structure from the DG category, retaining its chosen linear instances.
def integer_ext1 := extPresentation1 ℤ
def integer_ext2 := extPresentation2 ℤ
def rational_resolution1 := kProjectiveResolution1 ℚ
def rational_resolution2 := kProjectiveResolution2 ℚ
def rational_hom_comparison1 := homComplexComparison1 ℚ
def rational_hom_comparison2 := homComplexComparison2 ℚ
theorem rational_cubic : (extGenerator1 ℚ)^3=0 := extGenerator1_cube ℚ
theorem rational_quartic : (extGenerator2 ℚ)^4=0 := extGenerator2_fourth ℚ
theorem rational_end_positive1 : CategoryTheory.Limits.IsZero ((endDG1 ℚ).X.homology 7) :=
  end_cohomology_vanishes1 ℚ 7 (by decide)
theorem rational_end_negative2 : CategoryTheory.Limits.IsZero ((endDG2 ℚ).X.homology (-5)) :=
  end_cohomology_vanishes2 ℚ (-5) (by decide)

def paper_ext1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    Truncated k 3 ≃ₐ[k] ExtZero (data1 k) := extPresentation1 k
def paper_ext2 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    Truncated k 4 ≃ₐ[k] ExtZero (data2 k) := extPresentation2 k

end
end MaoLuExt.Examples
