import MaoLuDGSupport.ModuleInjectiveUnit
import MaoLuDGSupport.AdjunctionLinear
import DGAlgebra.DerivedLinear
import Mathlib.CategoryTheory.Triangulated.Adjunction

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

instance injectiveDerivedSection_additive : (injectiveDerivedSection A).Additive :=
  (injectiveDerivedSectionAdjunction A).right_adjoint_additive

instance injectiveDerivedSection_linear : (injectiveDerivedSection A).Linear R :=
  adjunction_right_linear R (injectiveDerivedSectionAdjunction A)

instance injectiveDerivedSection_commShift : (injectiveDerivedSection A).CommShift ℤ :=
  (injectiveDerivedSectionAdjunction A).rightAdjointCommShift ℤ

instance injectiveDerivedSectionAdjunction_commShift : (injectiveDerivedSectionAdjunction A).CommShift ℤ :=
  (injectiveDerivedSectionAdjunction A).commShift_of_leftAdjoint ℤ

instance injectiveDerivedSection_isTriangulated : (injectiveDerivedSection A).IsTriangulated :=
  (injectiveDerivedSectionAdjunction A).isTriangulated_rightAdjoint

instance injectiveDerivedSectionAdjunction_isTriangulated : (injectiveDerivedSectionAdjunction A).IsTriangulated :=
  Adjunction.IsTriangulated.mk'' _

end DGAlgebra
