import MaoLuDGSupport.ModuleProjectiveAdjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-! Triangulated functorial K-projective replacement. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

instance projectiveDerivedSection_additive : (projectiveDerivedSection A).Additive :=
  (projectiveDerivedSectionAdjunction A).left_adjoint_additive

instance projectiveDerivedSection_commShift : (projectiveDerivedSection A).CommShift ℤ :=
  (projectiveDerivedSectionAdjunction A).leftAdjointCommShift ℤ

instance projectiveDerivedSectionAdjunction_commShift :
    (projectiveDerivedSectionAdjunction A).CommShift ℤ :=
  (projectiveDerivedSectionAdjunction A).commShift_of_rightAdjoint ℤ

instance projectiveDerivedSection_isTriangulated : (projectiveDerivedSection A).IsTriangulated :=
  (projectiveDerivedSectionAdjunction A).isTriangulated_leftAdjoint

instance projectiveDerivedSectionAdjunction_isTriangulated :
    (projectiveDerivedSectionAdjunction A).IsTriangulated :=
  Adjunction.IsTriangulated.mk'' _

end DGAlgebra
