import MaoLuQuasiIsoPicard.EndModels

namespace MaoLuQuasiIsoPicard.Examples
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuDerivedPairs.Examples (A1 A2)
noncomputable section

def rational_end_model1 := endDPicModel1 ℚ
def rational_end_model2 := endDPicModel2 ℚ
def paper_end_model1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endDPicModel1 K
def paper_end_model2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endDPicModel2 K
def characteristic2_end_model1 := endDPicModel1 (ZMod 2)
def characteristic2_end_model2 := endDPicModel2 (ZMod 2)

def rational_identity1 := quasiIsoDPicEquiv (𝟙 (A1 ℚ)) (inferInstanceAs (QuasiIso (𝟙 (A1 ℚ).X)))
def rational_identity2 := quasiIsoDPicEquiv (𝟙 (A2 ℚ)) (inferInstanceAs (QuasiIso (𝟙 (A2 ℚ).X)))
def paper_identity1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  quasiIsoDPicEquiv (𝟙 (A1 K)) (inferInstanceAs (QuasiIso (𝟙 (A1 K).X)))
def paper_identity2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :=
  quasiIsoDPicEquiv (𝟙 (A2 K)) (inferInstanceAs (QuasiIso (𝟙 (A2 K).X)))
def characteristic2_identity1 :=
  quasiIsoDPicEquiv (𝟙 (A1 (ZMod 2))) (inferInstanceAs (QuasiIso (𝟙 (A1 (ZMod 2)).X)))
def characteristic2_identity2 :=
  quasiIsoDPicEquiv (𝟙 (A2 (ZMod 2))) (inferInstanceAs (QuasiIso (𝟙 (A2 (ZMod 2)).X)))

def rational_left_inverse1 := graphModel_leftInverse (koszulDualFormality1 ℚ) (koszulDualFormality1_quasiIso ℚ)
def rational_right_inverse1 := graphModel_rightInverse (koszulDualFormality1 ℚ) (koszulDualFormality1_quasiIso ℚ)
def rational_left_inverse2 := graphModel_leftInverse (koszulDualFormality2 ℚ) (koszulDualFormality2_quasiIso ℚ)
def rational_right_inverse2 := graphModel_rightInverse (koszulDualFormality2 ℚ) (koszulDualFormality2_quasiIso ℚ)

end
end MaoLuQuasiIsoPicard.Examples
