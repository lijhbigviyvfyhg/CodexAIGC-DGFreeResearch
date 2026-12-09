import MaoLuKoszulBidual.BidualNaturality

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def strictReverseHomFunctor (M : Bimod A B) :
    (LeftModule (opposite B))ᵒᵖ ⥤ LeftModule A :=
  homOpContravariant (oppositeBimodule M) ⋙ restrictScalars (oppositeInvolution A).inv

theorem strictReverseHomFunctor_obj (M : Bimod A B) (L : LeftModule (opposite B)) :
    (strictReverseHomFunctor M).obj (Opposite.op L) =
      (restrictScalars (oppositeInvolution A).inv).obj
        (homOpGradedAction (oppositeBimodule M) L).toModule := rfl

theorem strictReverseHomFunctor_map_hom (M : Bimod A B)
    {L L' : LeftModule (opposite B)} (f : L' ⟶ L) :
    ((strictReverseHomFunctor M).map f.op).hom =
      moduleHomPrecomp f (leftUnderlying (oppositeBimodule M)) := rfl

def strictHomUnit (M : Bimod A B) :
    𝟭 (LeftModule A) ⟶ (homOpContravariant M).rightOp ⋙ strictReverseHomFunctor M :=
  strictBidualUnit M

end
end MaoLuKoszulAdjunction
