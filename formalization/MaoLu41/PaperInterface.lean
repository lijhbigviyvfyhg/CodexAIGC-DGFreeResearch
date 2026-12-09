import MaoLu41.IntegerProducts
import MaoLu41.RawCoordinates
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace MaoLu41
variable {k : Type*} [Field k] [CharZero k]

/-- These are group models, not definitions of derived Picard groups. -/
abbrev PicardModel1 (k : Type*) [Field k] := Multiplicative ℤ × G1 k
abbrev PicardModel2 (k : Type*) [Field k] := Multiplicative ℤ × G2 k

/-- Conditional transport only: the two supplied model computations remain separate obligations. -/
theorem not_mulEquiv_of_picardModels {P Q : Type*} [Group P] [Group Q]
    (p : P ≃* PicardModel1 k) (q : Q ≃* PicardModel2 k) : ¬ Nonempty (P ≃* Q) := by
  rintro ⟨e⟩
  exact intProd_g1_not_mulEquiv_intProd_g2 ⟨p.symm.trans (e.trans q)⟩

theorem matrixSubgroups_not_mulEquiv :
    ¬ Nonempty (matrixSubgroup1 (k:=k) ≃* matrixSubgroup2 (k:=k)) := by
  rintro ⟨e⟩
  exact g1_not_mulEquiv_g2 ⟨matrix1Equiv.trans (e.trans matrix2Equiv.symm)⟩

theorem intProd_matrixSubgroups_not_mulEquiv :
    ¬ Nonempty ((Multiplicative ℤ × matrixSubgroup1 (k:=k)) ≃*
                (Multiplicative ℤ × matrixSubgroup2 (k:=k))) := by
  rintro ⟨e⟩
  exact intProd_g1_not_mulEquiv_intProd_g2
    ⟨(MulEquiv.prodCongr (MulEquiv.refl _) matrix1Equiv).trans
      (e.trans (MulEquiv.prodCongr (MulEquiv.refl _) matrix2Equiv.symm))⟩

/-- The paper's field hypotheses specialize the stronger arbitrary characteristic-zero result. -/
theorem paper_group_models_not_mulEquiv [IsAlgClosed k] :
    ¬ Nonempty (PicardModel1 k ≃* PicardModel2 k) :=
  intProd_g1_not_mulEquiv_intProd_g2

theorem paper_actual_matrix_models_not_mulEquiv [IsAlgClosed k] :
    ¬ Nonempty ((Multiplicative ℤ × matrixSubgroup1 (k:=k)) ≃*
                (Multiplicative ℤ × matrixSubgroup2 (k:=k))) :=
  intProd_matrixSubgroups_not_mulEquiv

end MaoLu41
