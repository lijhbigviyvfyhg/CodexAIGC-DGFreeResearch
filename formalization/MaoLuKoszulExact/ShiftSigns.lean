import MaoLuKoszulShift.NormalizedShift
import Mathlib.Algebra.Ring.Int.Parity

namespace MaoLuKoszulExact
open MaoLuKoszulShift

/-- Integer division is exact for the quadratic correction, including negative shifts. -/
theorem twice_half_shift (n : ℤ) : 2 * (n * (n-1) / 2) = n * (n-1) := by
  have h := Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
  omega

theorem half_shift_add (a b : ℤ) :
    (a+b)*(a+b-1)/2 = a*(a-1)/2 + b*(b-1)/2 + a*b := by
  have ha := twice_half_shift a
  have hb := twice_half_shift b
  have hab := twice_half_shift (a+b)
  nlinarith

/-- The actual signed source-shift coefficients obey integer-addition coherence. -/
theorem homShiftSign_add (a b q : ℤ) :
    homShiftSign (a+b) q = homShiftSign a q * homShiftSign b (q+a) := by
  unfold homShiftSign
  rw [half_shift_add,← Int.negOnePow_add]
  have he : (a+b)*(q+(a+b))+(a*(a-1)/2+b*(b-1)/2+a*b) =
      (a*(q+a)+a*(a-1)/2 + (b*(q+a+b)+b*(b-1)/2)) + 2*(a*b) := by ring
  rw [he,Int.negOnePow_add,Int.negOnePow_two_mul,mul_one]

theorem homShiftSign_zero (q : ℤ) : homShiftSign 0 q = 1 := by
  simp [homShiftSign]

end MaoLuKoszulExact
