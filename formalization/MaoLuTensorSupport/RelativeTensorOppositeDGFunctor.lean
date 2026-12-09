import MaoLuTensorSupport.RightModuleInverseCochain
import MaoLuDGSupport.RelativeTensorDGFunctor
import MaoLuTensorSupport.ModuleDGFunctorConeIso

universe u
open CategoryTheory
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorOppositeDGFunctor (N : LeftModule A) : ModuleDGFunctor (oppositeAlgebra A) where
  toFunctor := (rightModuleOppositeEquivalence A).inverse ⋙ (relativeTensorFunctor A).flip.obj N
  mapCochain M M' n := (relativeTensorRightCochainLinearMap
    ((rightModuleOppositeEquivalence A).inverse.obj M)
    ((rightModuleOppositeEquivalence A).inverse.obj M') N n).comp
      (rightModuleInverseCochainLinearMap M M' n)
  map_ofHom f := by
    change relativeTensorRightCochain (rightModuleInverseCochain (strictMapToModuleCocycle f).val) N = _
    rw [rightModuleInverseCochain_ofHom, relativeTensorRightCochain_ofHom]
    rfl
  map_comp f g h := by
    change relativeTensorRightCochain (rightModuleInverseCochain (moduleCochainComp f g h)) N = _
    rw [rightModuleInverseCochain_comp, relativeTensorRightCochain_comp]
    rfl
  map_differential f := by
    change δ _ _ (relativeTensorRightCochain (rightModuleInverseCochain f) N) = _
    rw [relativeTensorRightCochain_differential, rightModuleInverseCochain_differential]
    rfl

def relativeTensorOppositeConeIso (N : LeftModule A) {M M' : LeftModule (oppositeAlgebra A)}
    (f : M ⟶ M') :
    CochainComplex.mappingCone (relativeTensorMap ((rightModuleOppositeEquivalence A).inverse.map f) (𝟙 N)) ≅
      relativeTensor ((rightModuleOppositeEquivalence A).inverse.obj (moduleCone f)) N :=
  (relativeTensorOppositeDGFunctor N).coneIso f

end DGAlgebra
