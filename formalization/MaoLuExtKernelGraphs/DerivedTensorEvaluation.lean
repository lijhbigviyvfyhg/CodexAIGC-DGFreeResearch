import MaoLuFullEvaluation

namespace MaoLuExtKernelGraphs
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDerivedTensor
open MaoLuBimoduleBidual MaoLuKoszulEvaluation MaoLuFullEvaluation MaoLuKoszulRestricted
open MaoLuQuasiIsoPicard
noncomputable section
variable {k : Type} [Field k] {A B C : DGAlgebra.Algebra k}

/-- The actual cross-algebra derived tensor is computed by the strict tensor
when its right input is genuinely K-flat over the balancing algebra. -/
def crossDerivedTensorOfLeftFlatIso (M : Bimod B A) (N : Bimod A C)
    (hN : IsKFlat (InternalBimodule.toLeftModule N)) :
    (MaoLuDerivedPairs.derivedTensor B A C).obj
        ((toDerivedBimodule B A).obj M, (toDerivedBimodule A C).obj N) ≅
      (toDerivedBimodule B C).obj (M.tensorBimod N) := by
  let q := tensorMap (bimoduleResolutionMap M) (bimoduleResolutionMap N)
  have hq : QuasiIso q.hom := tensorMap_quasiIso_of_leftKFlat _ _
    (bimoduleResolution_quasiIso M) (bimoduleResolution_quasiIso N)
    (bimoduleResolution_kFlat N).1 hN
  letI : IsIso ((toDerivedBimodule B C).map q) := (toDerivedBimodule_map_isIso_iff B C q).2 hq
  exact MaoLuDerivedPairs.derivedTensorResolutionIso B A C M N ≪≫
    asIso ((toDerivedBimodule B C).map q)

def fullDerivedTensorHomEvaluationIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P)) (N : Bimod B C)
    (hN : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P))
      ((toDerived B).obj (InternalBimodule.toLeftModule N))) :
    (MaoLuDerivedPairs.derivedTensor B A C).obj
        ((toDerivedBimodule B A).obj P, (toDerivedBimodule A C).obj (fullHomObject P N)) ≅
      (toDerivedBimodule B C).obj N :=
  (MaoLuDerivedPairs.derivedTensor B A C).mapIso
      ((Iso.refl _).prod (leftProjectiveBimoduleModelDerivedIso (fullHomObject P N)).symm) ≪≫
    crossDerivedTensorOfLeftFlatIso P (leftProjectiveBimoduleModel (fullHomObject P N))
      (isKProjective_isKFlat _ (leftProjectiveBimoduleModel_projective (fullHomObject P N))) ≪≫
    resolvedFullHomEvaluationDerivedIso P hP hformality N hN

end
end MaoLuExtKernelGraphs
