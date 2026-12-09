import MaoLuKernelRecovery.BidualEvaluationComparison
import MaoLuKernelRecovery.OppositeEquivalence

set_option maxHeartbeats 1000000

namespace MaoLuKernelRecovery
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulEvaluation
noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

def fullOppositeBidualDerivedIso (P : Bimod A B)
    (hP : IsQuasiIso (bidualEvaluation P (regularModule A))) (T : Bimod A A)
    (hT : IsKProjective (InternalBimodule.toLeftModule T))
    (hc : MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj (InternalBimodule.toLeftModule T))) :
    (toDerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A)).obj
      ((bimoduleOppositeFunctor A A).obj T) ≅
    (toDerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A)).obj
      ((reverseHomStrict P).obj (Opposite.op (fullHomObject T P))) := by
  letI : IsIso ((toDerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A)).map
    (fullOppositeBidualEvaluation P T)) := Localization.inverts _
      (bimoduleQuasiIsomorphisms (oppositeAlgebra A) (oppositeAlgebra A)) _
      (fullOppositeBidualEvaluation_quasiIso P hP T hT hc)
  exact asIso ((toDerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A)).map
    (fullOppositeBidualEvaluation P T))

def fullHomKernelRecoveryIso (P : Bimod A B)
    (hP : IsQuasiIso (bidualEvaluation P (regularModule A)))
    (hI : IsKInjective (rightAsLeft P)) (T₁ T₂ : Bimod A A)
    (hp₁ : IsKProjective (InternalBimodule.toLeftModule T₁))
    (hp₂ : IsKProjective (InternalBimodule.toLeftModule T₂))
    (hc₁ : MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj (InternalBimodule.toLeftModule T₁)))
    (hc₂ : MaoLuCompact.IsCompact.{1,1,0} ((toDerived A).obj (InternalBimodule.toLeftModule T₂)))
    (e : (toDerivedBimodule A B).obj (fullHomObject T₁ P) ≅
      (toDerivedBimodule A B).obj (fullHomObject T₂ P)) :
    (toDerivedBimodule A A).obj T₁ ≅ (toDerivedBimodule A A).obj T₂ := by
  let eo : (toDerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A)).obj
      ((bimoduleOppositeFunctor A A).obj T₁) ≅
    (toDerivedBimodule (oppositeAlgebra A) (oppositeAlgebra A)).obj
      ((bimoduleOppositeFunctor A A).obj T₂) :=
    fullOppositeBidualDerivedIso P hP T₁ hp₁ hc₁ ≪≫
      ((reverseHomFunctorFactors P hI).app (Opposite.op (fullHomObject T₁ P))).symm ≪≫
      (reverseHomFunctor P hI).mapIso e.symm.op ≪≫
      (reverseHomFunctorFactors P hI).app (Opposite.op (fullHomObject T₂ P)) ≪≫
      (fullOppositeBidualDerivedIso P hP T₂ hp₂ hc₂).symm
  let E := oppositeDerivedEquivalence A A
  exact E.unitIso.app _ ≪≫ E.inverse.mapIso
    ((oppositeDerivedFactors A A).app T₁ ≪≫ eo ≪≫ ((oppositeDerivedFactors A A).app T₂).symm) ≪≫
    (E.unitIso.app _).symm

end
end MaoLuKernelRecovery
