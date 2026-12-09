import MaoLuKoszulDual.KoszulDualFormality

namespace MaoLuKoszulDual.Examples
open CategoryTheory HomologicalComplex DGAlgebra MaoLuExt MaoLuResolution
noncomputable section

def rational_formality1 := koszulDualFormality1 ℚ
def rational_formality2 := koszulDualFormality2 ℚ
theorem rational_formality1_quasiIso : QuasiIso rational_formality1.hom := koszulDualFormality1_quasiIso ℚ
theorem rational_formality2_quasiIso : QuasiIso rational_formality2.hom := koszulDualFormality2_quasiIso ℚ

def paper_formality1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := koszulDualFormality1 K
def paper_formality2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] := koszulDualFormality2 K
theorem paper_formality1_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    QuasiIso (paper_formality1 K).hom := koszulDualFormality1_quasiIso K
theorem paper_formality2_quasiIso (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    QuasiIso (paper_formality2 K).hom := koszulDualFormality2_quasiIso K

theorem integer_formality1_quasiIso : QuasiIso (koszulDualFormality1 ℤ).hom := koszulDualFormality1_quasiIso ℤ
theorem integer_formality2_quasiIso : QuasiIso (koszulDualFormality2 ℤ).hom := koszulDualFormality2_quasiIso ℤ
theorem characteristic2_formality1_quasiIso : QuasiIso (koszulDualFormality1 (ZMod 2)).hom :=
  koszulDualFormality1_quasiIso (ZMod 2)
theorem characteristic2_formality2_quasiIso : QuasiIso (koszulDualFormality2 (ZMod 2)).hom :=
  koszulDualFormality2_quasiIso (ZMod 2)

end
end MaoLuKoszulDual.Examples
