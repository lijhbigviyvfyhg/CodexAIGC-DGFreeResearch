import MaoLuKoszulEvaluation.PaperMorita

set_option maxHeartbeats 1000000

namespace MaoLuKoszulEvaluation
open CategoryTheory DGAlgebra MaoLuBimoduleBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B C : DGAlgebra.Algebra R}

def fullHomEvaluation (P : Bimod B A) (N : Bimod B C) :
    P.tensorBimod (fullHomObject P N) ⟶ N :=
  nativeBimoduleTensorHomCounitApp P N

theorem fullHomEvaluation_left (P : Bimod B A) (N : Bimod B C) :
    bimoduleLeftMap (fullHomEvaluation P N) =
      (bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule N) :=
  nativeBimoduleTensorHomCounitApp_leftMap P N

end

noncomputable section
variable {k : Type} [Field k] {A B C : DGAlgebra.Algebra k}

/-- The input to the tensor is resolved in the full envelope category. This
constructs a full-bimodule evaluation map before testing invertibility. -/
def resolvedFullHomEvaluation (P : Bimod B A) (N : Bimod B C) :
    P.tensorBimod (leftProjectiveBimoduleModel (fullHomObject P N)) ⟶ N :=
  Bimod.whiskerLeft P (leftProjectiveBimoduleModelMap (fullHomObject P N)) ≫
    fullHomEvaluation P N

theorem resolvedFullHomEvaluation_left (P : Bimod B A) (N : Bimod B C) :
    bimoduleLeftMap (resolvedFullHomEvaluation P N) =
      (bimoduleTensorModuleFunctor P).map
        (bimoduleLeftMap (leftProjectiveBimoduleModelMap (fullHomObject P N))) ≫
      (bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule N) := by
  change bimoduleLeftMap (Bimod.whiskerLeft P
    (leftProjectiveBimoduleModelMap (fullHomObject P N)) ≫ fullHomEvaluation P N) = _
  exact (bimoduleLeftMap_comp _ _).trans (congrArg₂ (fun f g => f ≫ g)
    (nativeBimoduleTensorLeft_leftMap P (leftProjectiveBimoduleModelMap (fullHomObject P N)))
    (fullHomEvaluation_left P N))

end
end MaoLuKoszulEvaluation
