import MaoLuDGSupport.ModuleDGFunctor
import MaoLuDGSupport.RelativeTensorCochainComposition

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorDGFunctor (M : RightModule A) : ModuleDGFunctor A where
  toFunctor := relativeTensorCovariant M
  mapCochain := relativeTensorLeftCochainLinearMap M
  map_ofHom := relativeTensorLeftCochain_ofHom M
  map_comp := relativeTensorLeftCochain_comp M
  map_differential := relativeTensorLeftCochain_differential M

end DGAlgebra
