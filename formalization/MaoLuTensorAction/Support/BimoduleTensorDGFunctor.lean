import MaoLuTensorAction.Support.BimoduleTensorDGMapComponents

universe u
open CategoryTheory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleTensorDGFunctor (P : Bimod B A) : ModuleDGFunctorToModule A B where
  toFunctor := bimoduleTensorModuleFunctor P
  mapCochain := bimoduleTensorCochainLinearMap P
  map_ofHom f := by
    apply Subtype.ext
    rw [bimoduleTensorCochainLinearMap_val P, relativeTensorLeftCochain_ofHom (bimoduleRightModule P) f]
    change Cochain.ofHom (relativeTensorMap (𝟙 (bimoduleRightModule P)) f) =
      Cochain.ofHom ((bimoduleTensorModuleFunctor P).map f).hom
    rw [bimoduleTensor_map_hom P f]
  map_comp {M N Q} {n m k} f g h := by
    apply Subtype.ext
    change (bimoduleTensorCochainLinearMap P M Q k (moduleCochainComp f g h)).val =
      (bimoduleTensorCochainLinearMap P M N n f).val.comp (bimoduleTensorCochainLinearMap P N Q m g).val h
    simp only [bimoduleTensorCochainLinearMap_val]
    exact relativeTensorLeftCochain_comp (bimoduleRightModule P) f g h
  map_differential f := bimoduleTensorCochainLinearMap_differential P f

end DGAlgebra
