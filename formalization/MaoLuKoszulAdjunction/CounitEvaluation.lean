import MaoLuKoszulAdjunction.CounitComparison

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem bidualEvaluation_evaluate (M : Bimod A B) (N : LeftModule A)
    (r : ℤ) (x : N.X.X r) (j q : ℤ) (h : j+r=q)
    (z : aLinearCochains N (leftUnderlying M) j) :
    ((bidualEvaluation M N).hom.f r x).val.v j q h z =
      (r*j).negOnePow • z.val.v r q (by omega) x := rfl

/-- The actual reverse evaluation, converted through both double-opposite
actions to a map into the original enhanced Hom functor. -/
def counterUnit (M : Bimod A B) (L : LeftModule (opposite B)) :
    L ⟶ (homOpGradedAction M ((strictReverseHomFunctor M).obj (Opposite.op L))).toModule :=
  bidualEvaluation (oppositeBimodule M) L ≫ counitComparisonMap M L

theorem counterUnit_val (M : Bimod A B) (L : LeftModule (opposite B))
    (r : ℤ) (x : L.X.X r) :
    ((counterUnit M L).hom.f r x).val = bidualValueCochain (oppositeBimodule M) L r x := by
  change ((counitComparisonMap M L).hom.f r
    ((bidualEvaluation (oppositeBimodule M) L).hom.f r x)).val = _
  rw [counitComparisonMap_val]
  rfl

theorem counterUnit_evaluate (M : Bimod A B) (L : LeftModule (opposite B))
    (r : ℤ) (x : L.X.X r) (j q : ℤ) (h : j+r=q)
    (z : aLinearCochains L (leftUnderlying (oppositeBimodule M)) j) :
    ((counterUnit M L).hom.f r x).val.v j q h z =
      (r*j).negOnePow • z.val.v r q (by omega) x := by
  rw [counterUnit_val]
  rfl

end
end MaoLuKoszulAdjunction
