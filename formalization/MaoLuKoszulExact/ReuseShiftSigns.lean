import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.Ring

/-! Integer identities for the signs in source shifts of a Hom complex. -/

namespace MaoLuKoszulExact

theorem shiftSignExponent_add (a b : ℤ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  obtain ⟨x, hx⟩ := Int.even_mul_pred_self a
  obtain ⟨y, hy⟩ := Int.even_mul_pred_self b
  obtain ⟨z, hz⟩ := Int.even_mul_pred_self (a + b)
  have hp : (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by ring
  omega

theorem shiftSignExponent_neg (a : ℤ) :
    (-a) * (-a - 1) / 2 = a * (a - 1) / 2 + a := by
  obtain ⟨x, hx⟩ := Int.even_mul_pred_self a
  obtain ⟨y, hy⟩ := Int.even_mul_pred_self (-a)
  have hp : (-a) * (-a - 1) = a * (a - 1) + 2 * a := by ring
  omega

end MaoLuKoszulExact
