import MaoLuExplicitLifts.Substitutions
import MaoLuExplicitLifts.DGMaps

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory
noncomputable section
variable {R : Type} [CommRing R]

variable {k : Type} [Field k]

def triangular1AlgEquiv (a : k) (ha : a ≠ 0) (b : k) : PaperAlgebra k ≃ₐ[k] PaperAlgebra k :=
  AlgEquiv.ofAlgHom (triangular1 a b) (triangular1 a⁻¹ (-b/a^3)) (by
    rw [triangular1_comp, show a*a⁻¹=1 from mul_inv_cancel₀ ha,
      show (a⁻¹)^2*b+a*(-b/a^3)=0 by field_simp; ring]
    exact triangular1_one) (by
    rw [triangular1_comp, show a⁻¹*a=1 from inv_mul_cancel₀ ha,
      show a^2*(-b/a^3)+a⁻¹*b=0 by field_simp; ring]
    exact triangular1_one)

def triangular2AlgEquiv (a : k) (ha : a ≠ 0) (b c : k) : PaperAlgebra k ≃ₐ[k] PaperAlgebra k :=
  AlgEquiv.ofAlgHom (triangular2 a b c)
    (triangular2 a⁻¹ (-b/a^3) ((2*b^2-a*c)/a^5)) (by
    rw [triangular2_comp, show a*a⁻¹=1 from mul_inv_cancel₀ ha,
      show (a⁻¹)^2*b+a*(-b/a^3)=0 by field_simp; ring,
      show (a⁻¹)^3*c+2*a⁻¹*(-b/a^3)*b+a*((2*b^2-a*c)/a^5)=0 by field_simp; ring]
    exact triangular2_one) (by
    rw [triangular2_comp, show a⁻¹*a=1 from inv_mul_cancel₀ ha,
      show a^2*(-b/a^3)+a⁻¹*b=0 by field_simp; ring,
      show a^3*((2*b^2-a*c)/a^5)+2*a*b*(-b/a^3)+a⁻¹*c=0 by field_simp; ring]
    exact triangular2_one)

def originalDGAut1 (a : k) (ha : a ≠ 0) (b : k) : CategoryTheory.Aut (dgAlgebra (data1 k)) :=
  homogeneousDGAutomorphism (data1 k) (triangular1AlgEquiv a ha b)
    (triangular1_gen_degree a b) (triangular1_gen_degree a⁻¹ (-b/a^3))
    (triangular1_d a b) (triangular1_d a⁻¹ (-b/a^3))

def originalDGAut2 (a : k) (ha : a ≠ 0) (b c : k) : CategoryTheory.Aut (dgAlgebra (data2 k)) :=
  homogeneousDGAutomorphism (data2 k) (triangular2AlgEquiv a ha b c)
    (triangular2_gen_degree a b c) (triangular2_gen_degree a⁻¹ (-b/a^3) ((2*b^2-a*c)/a^5))
    (triangular2_d a b c) (triangular2_d a⁻¹ (-b/a^3) ((2*b^2-a*c)/a^5))

end
end MaoLuExplicitLifts
