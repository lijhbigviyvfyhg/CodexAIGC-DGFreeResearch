import MaoLuDG.GradedPresentation
import MaoLuDG.Nonboundaries
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace MaoLuDG
noncomputable section

/-- The quotient ring uses exactly the kernel/image quotient module accepted in the preceding unit. -/
def underlyingCohomologyEquiv {R : Type} [CommRing R] (D : DGData R) :
    CohomologyRing D ≃ₗ[R] TotalCohomology D.d := LinearEquiv.refl R _

namespace CohomologyExamples

def rational_prop2_1 : PaperCohomologyPresentation ℚ ≃ₐ[ℚ] CohomologyRing (data1 ℚ) := proposition2_1 ℚ
def rational_prop3_1 : PaperCohomologyPresentation ℚ ≃ₐ[ℚ] CohomologyRing (data2 ℚ) := proposition3_1 ℚ
def integer_prop2_1 : PaperCohomologyPresentation ℤ ≃ₐ[ℤ] CohomologyRing (data1 ℤ) := proposition2_1 ℤ
def integer_prop3_1 : PaperCohomologyPresentation ℤ ≃ₐ[ℤ] CohomologyRing (data2 ℤ) := proposition3_1 ℤ
def paper_field_prop2_1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    PaperCohomologyPresentation k ≃ₐ[k] CohomologyRing (data1 k) := proposition2_1 k
def paper_field_prop3_1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    PaperCohomologyPresentation k ≃ₐ[k] CohomologyRing (data2 k) := proposition3_1 k

theorem rational_graded_prop2_1 (n : ℕ) (x : PaperCohomologyPresentation ℚ) :
    x ∈ presentationDegree ℚ n ↔ proposition2_1 ℚ x ∈ cohomologyDegree (data1 ℚ) n :=
  proposition2_1_graded ℚ n x

theorem rational_graded_prop3_1 (n : ℕ) (x : PaperCohomologyPresentation ℚ) :
    x ∈ presentationDegree ℚ n ↔ proposition3_1 ℚ x ∈ cohomologyDegree (data2 ℚ) n :=
  proposition3_1_graded ℚ n x

theorem paper_cohomology_rings (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    Nonempty (CohomologyRing (data1 k) ≃ₐ[k] CohomologyRing (data2 k)) := cohomologyRings_equiv k

end CohomologyExamples
end
end MaoLuDG
