import MaoLuDGSupport.RelativeTensorDGFunctor
import MaoLuDGSupport.ModuleDGFunctorLinear
import MaoLuDGSupport.ModuleDGFunctorHomotopy
import MaoLuDGSupport.RelativeTensorHomotopyFunctor

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

instance relativeTensorCovariant_additive (M : RightModule A) : (relativeTensorCovariant M).Additive :=
  ModuleDGFunctor.toFunctor_additive (relativeTensorDGFunctor M)

instance relativeTensorCovariant_linear (M : RightModule A) : (relativeTensorCovariant M).Linear R :=
  ModuleDGFunctor.toFunctor_linear (relativeTensorDGFunctor M)

instance relativeTensorHomotopyCovariant_additive (M : RightModule A) :
    (relativeTensorHomotopyCovariant M).Additive :=
  ModuleDGFunctor.toHomotopy_additive (relativeTensorDGFunctor M)

end DGAlgebra
