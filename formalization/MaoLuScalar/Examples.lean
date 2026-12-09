import MaoLuScalar.EndDerivedModels

namespace MaoLuScalar.Examples
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual
noncomputable section

def rational_end_model1 := endDerivedModel1 ℚ
def rational_end_model2 := endDerivedModel2 ℚ
def paper_end_model1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endDerivedModel1 K
def paper_end_model2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endDerivedModel2 K
def integer_end_model1 := endDerivedModel1 ℤ
def integer_end_model2 := endDerivedModel2 ℤ
def characteristic2_end_model1 := endDerivedModel1 (ZMod 2)
def characteristic2_end_model2 := endDerivedModel2 (ZMod 2)

theorem rational_restriction1 : (derivedRestrictScalars (koszulDualFormality1 ℚ)).IsEquivalence :=
  endRestriction1_isEquivalence ℚ
theorem rational_restriction2 : (derivedRestrictScalars (koszulDualFormality2 ℚ)).IsEquivalence :=
  endRestriction2_isEquivalence ℚ
theorem paper_restriction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (derivedRestrictScalars (koszulDualFormality1 K)).IsEquivalence := endRestriction1_isEquivalence K
theorem paper_restriction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (derivedRestrictScalars (koszulDualFormality2 K)).IsEquivalence := endRestriction2_isEquivalence K

theorem paper_exact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (derivedRestrictScalars (koszulDualFormality1 K)).IsTriangulated := endRestriction1_isTriangulated K
theorem paper_exact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    (derivedRestrictScalars (koszulDualFormality2 K)).IsTriangulated := endRestriction2_isTriangulated K

end
end MaoLuScalar.Examples
