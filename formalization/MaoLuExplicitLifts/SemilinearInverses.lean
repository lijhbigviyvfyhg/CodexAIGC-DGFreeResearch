import MaoLuExplicitLifts.SemilinearComposition

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory
noncomputable section
variable {k : Type} [Field k]

theorem triangularVector1_inv_left (a : k) (ha : a ≠ 0) (b : k) (z : F k 3) :
    triangularVector1 a⁻¹ (-b/a^3) (triangularVector1 a b z) = z := by
  rw [triangularVector1_comp, show a⁻¹*a=1 from inv_mul_cancel₀ ha,
    show a^2*(-b/a^3)+a⁻¹*b=0 by field_simp; ring, triangularVector1_one]

theorem triangularVector1_inv_right (a : k) (ha : a ≠ 0) (b : k) (z : F k 3) :
    triangularVector1 a b (triangularVector1 a⁻¹ (-b/a^3) z) = z := by
  rw [triangularVector1_comp, show a*a⁻¹=1 from mul_inv_cancel₀ ha,
    show (a⁻¹)^2*b+a*(-b/a^3)=0 by field_simp; ring, triangularVector1_one]

theorem triangularVector2_inv_left (a : k) (ha : a ≠ 0) (b c : k) (z : F k 4) :
    triangularVector2 a⁻¹ (-b/a^3) ((2*b^2-a*c)/a^5) (triangularVector2 a b c z) = z := by
  rw [triangularVector2_comp, show a⁻¹*a=1 from inv_mul_cancel₀ ha,
    show a^2*(-b/a^3)+a⁻¹*b=0 by field_simp; ring,
    show a^3*((2*b^2-a*c)/a^5)+2*a*b*(-b/a^3)+a⁻¹*c=0 by field_simp; ring,
    triangularVector2_one]

theorem triangularVector2_inv_right (a : k) (ha : a ≠ 0) (b c : k) (z : F k 4) :
    triangularVector2 a b c (triangularVector2 a⁻¹ (-b/a^3) ((2*b^2-a*c)/a^5) z) = z := by
  rw [triangularVector2_comp, show a*a⁻¹=1 from mul_inv_cancel₀ ha,
    show (a⁻¹)^2*b+a*(-b/a^3)=0 by field_simp; ring,
    show (a⁻¹)^3*c+2*a⁻¹*(-b/a^3)*b+a*((2*b^2-a*c)/a^5)=0 by field_simp; ring,
    triangularVector2_one]

def triangularVectorEquiv1 (a : k) (ha : a ≠ 0) (b : k) : F k 3 ≃ₗ[k] F k 3 where
  toLinearMap := triangularVector1 a b
  invFun := triangularVector1 a⁻¹ (-b/a^3)
  left_inv := triangularVector1_inv_left a ha b
  right_inv := triangularVector1_inv_right a ha b

def triangularVectorEquiv2 (a : k) (ha : a ≠ 0) (b c : k) : F k 4 ≃ₗ[k] F k 4 where
  toLinearMap := triangularVector2 a b c
  invFun := triangularVector2 a⁻¹ (-b/a^3) ((2*b^2-a*c)/a^5)
  left_inv := triangularVector2_inv_left a ha b c
  right_inv := triangularVector2_inv_right a ha b c

end
end MaoLuExplicitLifts
