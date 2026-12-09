import MaoLu41.PaperInterface

namespace MaoLu41.Examples

theorem rational_groups : ¬ Nonempty (G1 ℚ ≃* G2 ℚ) := g1_not_mulEquiv_g2

theorem rational_integer_products :
    ¬ Nonempty ((Multiplicative ℤ × G1 ℚ) ≃* (Multiplicative ℤ × G2 ℚ)) :=
  intProd_g1_not_mulEquiv_intProd_g2

theorem rational_matrix_groups :
    ¬ Nonempty (matrixSubgroup1 (k:=ℚ) ≃* matrixSubgroup2 (k:=ℚ)) :=
  matrixSubgroups_not_mulEquiv

theorem rational_integer_matrix_products :
    ¬ Nonempty ((Multiplicative ℤ × matrixSubgroup1 (k:=ℚ)) ≃*
                (Multiplicative ℤ × matrixSubgroup2 (k:=ℚ))) :=
  intProd_matrixSubgroups_not_mulEquiv

theorem algebraically_closed_call (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    ¬ Nonempty (PicardModel1 k ≃* PicardModel2 k) := paper_group_models_not_mulEquiv

theorem conditional_interface_call (k P Q : Type*) [Field k] [CharZero k] [Group P] [Group Q]
    (p : P ≃* PicardModel1 k) (q : Q ≃* PicardModel2 k) : ¬ Nonempty (P ≃* Q) :=
  not_mulEquiv_of_picardModels p q

theorem rational_raw_product :
    mk1 (Units.mk0 (2:ℚ) (by norm_num)) 3 * mk1 (Units.mk0 (5:ℚ) (by norm_num)) 7 =
      mk1 (Units.mk0 (10:ℚ) (by norm_num)) 89 := by
  rw [mk1_mul]
  apply congrArg₂ mk1
  · apply Units.ext; norm_num
  · norm_num

theorem rational_unipotent_product : u2 (1:ℚ) 2 * u2 3 4 = u2 4 12 := by
  rw [u2_mul]
  norm_num

end MaoLu41.Examples
