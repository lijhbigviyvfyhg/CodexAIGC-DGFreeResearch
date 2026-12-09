import MaoLuEnvelope.MonoidalPicardTransport

namespace MaoLuEnvelope.Examples
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual
noncomputable section

def rational_bimodule_model1 := endBimoduleModel1 ℚ
def rational_bimodule_model2 := endBimoduleModel2 ℚ
def paper_bimodule_model1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endBimoduleModel1 K
def paper_bimodule_model2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := endBimoduleModel2 K
def characteristic2_bimodule_model1 := endBimoduleModel1 (ZMod 2)
def characteristic2_bimodule_model2 := endBimoduleModel2 (ZMod 2)

theorem rational_enveloping1 :
    QuasiIso (envelopingMap (koszulDualFormality1 ℚ) (koszulDualFormality1 ℚ)).hom := endEnveloping1_quasiIso ℚ
theorem rational_enveloping2 :
    QuasiIso (envelopingMap (koszulDualFormality2 ℚ) (koszulDualFormality2 ℚ)).hom := endEnveloping2_quasiIso ℚ
theorem paper_enveloping1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    QuasiIso (envelopingMap (koszulDualFormality1 K) (koszulDualFormality1 K)).hom := endEnveloping1_quasiIso K
theorem paper_enveloping2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    QuasiIso (envelopingMap (koszulDualFormality2 K) (koszulDualFormality2 K)).hom := endEnveloping2_quasiIso K
theorem characteristic2_enveloping1 :
    QuasiIso (envelopingMap (koszulDualFormality1 (ZMod 2)) (koszulDualFormality1 (ZMod 2))).hom :=
  endEnveloping1_quasiIso (ZMod 2)
theorem characteristic2_enveloping2 :
    QuasiIso (envelopingMap (koszulDualFormality2 (ZMod 2)) (koszulDualFormality2 (ZMod 2))).hom :=
  endEnveloping2_quasiIso (ZMod 2)

def rational_mixed_model := mixedEndBimoduleModel ℚ
def paper_mixed_model (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := mixedEndBimoduleModel K
def characteristic2_mixed_model := mixedEndBimoduleModel (ZMod 2)
theorem rational_mixed_quasiIso :
    QuasiIso (envelopingMap (koszulDualFormality1 ℚ) (koszulDualFormality2 ℚ)).hom := mixedEndEnveloping_quasiIso ℚ

end
end MaoLuEnvelope.Examples
