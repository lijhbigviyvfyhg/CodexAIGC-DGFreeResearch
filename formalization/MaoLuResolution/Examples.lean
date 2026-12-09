import MaoLuResolution.IntegerComplex
import MaoLuResolution.HomComplex

namespace MaoLuResolution.Examples
open MaoLuResolution HomologicalComplex
noncomputable section

theorem rational_augmentation1 : QuasiIso (augmentation1 ℚ) := augmentation1_quasiIso ℚ
theorem rational_augmentation2 : QuasiIso (augmentation2 ℚ) := augmentation2_quasiIso ℚ
theorem integer_augmentation1 : QuasiIso (augmentation1 ℤ) := augmentation1_quasiIso ℤ
theorem integer_augmentation2 : QuasiIso (augmentation2 ℤ) := augmentation2_quasiIso ℤ

theorem paper_augmentation1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    QuasiIso (augmentation1 k) := augmentation1_quasiIso k
theorem paper_augmentation2 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    QuasiIso (augmentation2 k) := augmentation2_quasiIso k

theorem rational_integer_augmentation1 : QuasiIso (integerAugmentation1 ℚ) := integerAugmentation1_quasiIso ℚ
theorem rational_integer_augmentation2 : QuasiIso (integerAugmentation2 ℚ) := integerAugmentation2_quasiIso ℚ

def rational_hom1 : homPiece ℚ 3 0 ≃ₗ[ℚ] (Fin 3 → ℚ) := homZeroEquiv
def rational_hom2 : homPiece ℚ 4 0 ≃ₗ[ℚ] (Fin 4 → ℚ) := homZeroEquiv

theorem rational_positive1 (q : ℕ) (hq : 0<q) (x : F ℚ 3) (hx : VectorDegree q x) (hd : df1 ℚ x=0) :
    ∃ v : F ℚ 3, VectorDegree (q-1) v ∧ df1 ℚ v=x := positive_cycles1 hq x hx hd
theorem rational_positive2 (q : ℕ) (hq : 0<q) (x : F ℚ 4) (hx : VectorDegree q x) (hd : df2 ℚ x=0) :
    ∃ v : F ℚ 4, VectorDegree (q-1) v ∧ df2 ℚ v=x := positive_cycles2 hq x hx hd

def rational_hom_complex1 : CochainComplex (ModuleCat ℚ) ℤ := homComplex1 ℚ
def rational_hom_complex2 : CochainComplex (ModuleCat ℚ) ℤ := homComplex2 ℚ

end
end MaoLuResolution.Examples
