import MaoLuTensorAction.Support.ModuleDGFunctorToModule
import MaoLuScalarSupport.ModuleRestrictionEnriched

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def restrictScalarsDGFunctor (u : A ⟶ B) : ModuleDGFunctorToModule B A where
  toFunctor := restrictScalars u
  mapCochain := restrictScalarsCochainLinearMap u
  map_ofHom _ := Subtype.ext rfl
  map_comp _ _ _ := Subtype.ext rfl
  map_differential _ := Subtype.ext rfl

def restrictScalarsDGFunctorHomotopyIso (u : A ⟶ B) :
    (restrictScalarsDGFunctor u).toHomotopy ≅ restrictScalarsHomotopy u := Iso.refl _

end DGAlgebra
