import MaoLuDG.Nonboundaries

namespace MaoLuDG.Examples

theorem rational_d1 (x : PaperAlgebra ℚ) : d1 ℚ (d1 ℚ x) = 0 := d1_square_zero x
theorem rational_d2 (x : PaperAlgebra ℚ) : d2 ℚ (d2 ℚ x) = 0 := d2_square_zero x
theorem integer_d1 (x : PaperAlgebra ℤ) : d1 ℤ (d1 ℤ x) = 0 := d1_square_zero x

theorem rational_cycle1 : cycleClass (d1 ℚ) (cycle1 ℚ) cycle1_closed ≠ 0 := cycle1_class_ne_zero
theorem rational_cycle2 : cycleClass (d2 ℚ) (cycle2 ℚ) cycle2_closed ≠ 0 := cycle2_class_ne_zero

theorem rational_leibniz (y : PaperAlgebra ℚ) :
    d2 ℚ (gen ℚ 0*y) = d2 ℚ (gen ℚ 0)*y - gen ℚ 0*d2 ℚ y := by
  simpa only [pow_one,neg_one_smul,sub_eq_add_neg] using
    d2_graded_leibniz (inDegree_gen (R:=ℚ) 0) y

theorem field_cycle1 (k : Type) [Field k] :
    cycleClass (d1 k) (cycle1 k) cycle1_closed ≠ 0 := cycle1_class_ne_zero

theorem field_cycle2 (k : Type) [Field k] :
    cycleClass (d2 k) (cycle2 k) cycle2_closed ≠ 0 := cycle2_class_ne_zero

end MaoLuDG.Examples
