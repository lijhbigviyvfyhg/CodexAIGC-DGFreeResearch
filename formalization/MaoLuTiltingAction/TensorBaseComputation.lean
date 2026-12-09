import MaoLuTiltingAction.BaseRestriction

namespace MaoLuTiltingAction
open CategoryTheory DGAlgebra MaoLuBimod MaoLuQuasiIsoPicard MaoLuDerivedTensor
noncomputable section
variable {k : Type} [Field k] (A B C : DGAlgebra.Algebra k)

def derivedCrossTensorOfLeftFlatIso (M : Bimod A B) (N : Bimod B C)
    (hN : IsKFlat ((forgetRightAction B C).obj N)) :
    (MaoLuDerivedPairs.derivedTensor A B C).obj
      ((toDerivedBimodule A B).obj M,(toDerivedBimodule B C).obj N) ≅
        (toDerivedBimodule A C).obj (M.tensorBimod N) := by
  let Q := toDerivedBimodule A C
  let q := tensorMap (A := A) (B := B) (C := C) (bimoduleResolutionMap M) (bimoduleResolutionMap N)
  have hq : QuasiIso q.hom := tensorMap_quasiIso_of_leftKFlat _ _
    (bimoduleResolution_quasiIso M) (bimoduleResolution_quasiIso N)
    (MaoLuDerivedTensor.bimoduleResolution_kFlat N).1 hN
  letI : IsIso (Q.map q) := (toDerivedBimodule_map_isIso_iff A C q).2 hq
  exact MaoLuDerivedPairs.derivedTensorResolutionIso A B C M N ≪≫ asIso (Q.map q)

def derivedTensorBaseGraphIso (M : Bimod A A) :
    (MaoLuDerivedPairs.derivedTensor A A (baseAlgebra k)).obj
      ((toDerivedBimodule A A).obj M,(toDerivedBimodule A (baseAlgebra k)).obj (baseGraph A)) ≅
        (toDerivedBimodule A (baseAlgebra k)).obj
          ((baseBimoduleEquivalence A).functor.obj ((forgetRightAction A A).obj M)) :=
  derivedCrossTensorOfLeftFlatIso A A (baseAlgebra k) M (baseGraph A) (graph_left_kFlat (baseMap A)) ≪≫
    (toDerivedBimodule A (baseAlgebra k)).mapIso (strictTensorBaseGraphIso A M)

def derivedTensorBaseModuleIso (M : Bimod A A) :
    (derivedBaseBimoduleEquivalence A).functor.obj
      ((MaoLuDerivedPairs.derivedTensor A A (baseAlgebra k)).obj
        ((toDerivedBimodule A A).obj M,(toDerivedBimodule A (baseAlgebra k)).obj (baseGraph A))) ≅
      (toDerived A).obj ((forgetRightAction A A).obj M) :=
  (derivedBaseBimoduleEquivalence A).functor.mapIso (derivedTensorBaseGraphIso A M) ≪≫
    (derivedBaseBimoduleFactors A).app
      ((baseBimoduleEquivalence A).functor.obj ((forgetRightAction A A).obj M)) ≪≫
        (toDerived A).mapIso (((baseBimoduleEquivalence A).unitIso.app ((forgetRightAction A A).obj M)).symm)

end
end MaoLuTiltingAction
