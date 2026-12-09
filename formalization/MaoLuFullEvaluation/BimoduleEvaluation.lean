import MaoLuFullEvaluation.ReflectEvaluation

set_option maxHeartbeats 1000000

namespace MaoLuFullEvaluation
open CategoryTheory DGAlgebra MaoLuKoszulEvaluation MaoLuKoszulRestricted MaoLuBimoduleBidual MaoLuBimod
noncomputable section
variable {k : Type} [Field k] {A B C : DGAlgebra.Algebra k}

/-- The map was constructed with both actions in accepted55. Its underlying
quasi-isomorphism is now proved using the actual compact Morita reflection. -/
theorem resolvedFullHomEvaluation_quasiIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P)) (N : Bimod B C)
    (hN : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P))
      ((toDerived B).obj (InternalBimodule.toLeftModule N))) :
    bimoduleQuasiIsomorphisms B C (resolvedFullHomEvaluation P N) := by
  have h := projective_evaluation_quasiIso P hP hformality
    (bimoduleLeftMap (leftProjectiveBimoduleModelMap (fullHomObject P N)))
    (leftProjectiveBimoduleModelMap_quasiIso (fullHomObject P N))
    (leftProjectiveBimoduleModel_projective (fullHomObject P N)) hN
  change IsQuasiIso (bimoduleLeftMap (resolvedFullHomEvaluation P N))
  rw [resolvedFullHomEvaluation_left]
  exact h

def resolvedFullHomEvaluationDerivedIso (P : Bimod B A)
    (hP : IsKProjective (InternalBimodule.toLeftModule P))
    (hformality : IsQuasiIso (MaoLuKoszulGenerators.rightActionUnit P)) (N : Bimod B C)
    (hN : retractCells ((toDerived B).obj (InternalBimodule.toLeftModule P))
      ((toDerived B).obj (InternalBimodule.toLeftModule N))) :
    (toDerivedBimodule B C).obj
        (P.tensorBimod (leftProjectiveBimoduleModel (fullHomObject P N))) ≅
      (toDerivedBimodule B C).obj N := by
  letI : IsIso ((toDerivedBimodule B C).map (resolvedFullHomEvaluation P N)) :=
    Localization.inverts (toDerivedBimodule B C) (bimoduleQuasiIsomorphisms B C)
      _ (resolvedFullHomEvaluation_quasiIso P hP hformality N hN)
  exact asIso ((toDerivedBimodule B C).map (resolvedFullHomEvaluation P N))

end
end MaoLuFullEvaluation
