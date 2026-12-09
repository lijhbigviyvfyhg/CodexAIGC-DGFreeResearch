import MaoLuKoszulGenerators.DoubleOppositeUnderlying
import MaoLuKoszulBidual.ReverseImages

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- Reverse derived Hom on the genuine opposite regular module computes M
with its full original left A action. Regular-source K-projectivity suffices. -/
def reverseHomOpOnRegular (M : Bimod A B) :
    (reverseHomOpFunctor M).obj
        (Opposite.op ((toDerived (opposite B)).obj (regularModule (opposite B)))) ≅
      (toDerived A).obj (leftUnderlying M) :=
  (doubleOppositeDerived A).functor.mapIso (derivedHomOpOnRegular (oppositeBimodule M)) ≪≫
    (quasiIsoStrictDerivedFactors (oppositeInvolution A).inv (by infer_instance)).app
      (rightAsLeft (oppositeBimodule M)) ≪≫
        (toDerived A).mapIso (doubleOppositeUnderlyingIso M)

end
end MaoLuKoszulGenerators
