import MaoLuKoszulAdjunction.DerivedUnitFactors
import MaoLuKoszulFunctors.DerivedHomModels

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def projectiveDerivedEmbeddingOnProjective (N : LeftModule A) (hN : IsKProjective N) :
    (projectiveDerivedEmbedding A).obj ((toDerived A).obj N) ≅ (toModuleHomotopy A).obj N :=
  (homotopyKProjective A).ι.mapIso
    ((kProjectiveStrictDerivedEquivalenceAll A).inverse.mapIso (kProjectiveModelImageIso N hN).symm ≪≫
      ((kProjectiveStrictDerivedEquivalenceAll A).unitIso.app (kProjectiveModel N hN)).symm)

/-- A strict canonical evaluation quasi-isomorphism on a K-projective
source gives the genuine derived adjunction unit isomorphism. -/
theorem derivedHomUnitOnProjective_isIso (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    (N : LeftModule A) (hN : IsKProjective N) (hη : IsQuasiIso (bidualEvaluation M N)) :
    IsIso ((derivedHomAdjunction M).unit.app ((toDerived A).obj N)) := by
  apply derivedHomUnit_isIso_of_homotopyUnit M hM
  have hη' : IsIso ((homotopyToStrictDerived A).map
      ((homotopyHomAdjunction M).unit.app ((toModuleHomotopy A).obj N))) := by
    change IsIso ((toModuleHomotopy A ⋙ homotopyToStrictDerived A).map (bidualEvaluation M N))
    exact (NatIso.isIso_map_iff (derivedEquivalenceInverseFactors A) _).2
      ((toDerived_map_isIso_iff A _).2 hη)
  exact (NatTrans.isIso_app_iff_of_iso
    (Functor.whiskerRight (homotopyHomAdjunction M).unit (homotopyToStrictDerived A))
    (projectiveDerivedEmbeddingOnProjective N hN)).2 hη'

end
end MaoLuKoszulAdjunction
