import MaoLuKoszulAdjunction.ProjectiveEmbedding
import MaoLuKoszulAdjunction.HomotopyAdjunction
import Mathlib.CategoryTheory.Adjunction.Opposites

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def derivedReverseHomFunctor (M : Bimod A B) : (Derived (opposite B))ᵒᵖ ⥤ Derived A :=
  (projectiveDerivedEmbedding (opposite B)).op ⋙ reverseHomotopyFunctor M ⋙ homotopyToStrictDerived A

/-- Actual enhanced derived Hom adjunction. Both derived source variables
are modeled by genuine K-projective modules; no injectivity hypothesis on
the bimodule or whole-category Koszul equivalence is assumed. -/
def derivedHomAdjunction (M : Bimod A B) :
    (derivedHomOpFunctor M).rightOp ⊣ derivedReverseHomFunctor M :=
  ((projectiveEmbeddingAdjunction A).comp (homotopyHomAdjunction M)).comp
    (projectiveEmbeddingAdjunction (opposite B)).op

end
end MaoLuKoszulAdjunction
