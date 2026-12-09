import Mathlib.CategoryTheory.Adjunction.Additive
import MaoLuDGSupport.AdjunctionLinear
import MaoLuDGSupport.RelativeTensorHomAdjunction
import MaoLuDGSupport.RelativeTensorLinear

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

instance relativeTensorHomModuleFunctor_additive (M : RightModule A) :
    (relativeTensorHomModuleFunctor M).Additive := (relativeTensorHomAdjunction M).right_adjoint_additive

instance relativeTensorHomModuleFunctor_linear (M : RightModule A) :
    (relativeTensorHomModuleFunctor M).Linear R := adjunction_right_linear R (relativeTensorHomAdjunction M)

def relativeTensorHomLinearEquiv (M : RightModule A) (N : LeftModule A) (K : Complex.{u, u} R) :
    (relativeTensor M N ⟶ K) ≃ₗ[R] (N ⟶ relativeTensorHomModule M K) :=
  adjunctionHomLinearEquiv R (relativeTensorHomAdjunction M) N K

end DGAlgebra

