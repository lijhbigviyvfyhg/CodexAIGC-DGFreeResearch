import MaoLuDGSupport.AdjunctionLinear
import MaoLuDGSupport.ModuleProjectiveSectionTriangulated
import DGAlgebra.DerivedLinear

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
instance projectiveDerivedSection_linear : (projectiveDerivedSection A).Linear R :=
  adjunction_left_linear R (projectiveDerivedSectionAdjunction A)
end DGAlgebra
