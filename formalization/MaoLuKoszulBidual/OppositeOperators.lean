import MaoLuKoszulFunctors.OppositeBimodule

namespace MaoLuKoszulBidual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem oppositeBimodule_double_action (M : Bimod A B) :
    actionMap (rightAsLeft (oppositeBimodule M)) = actionMap (leftUnderlying M) := by
  change braidMap A.X M.X ≫ (leftOppositeRight (leftUnderlying M)).actRight = _
  rw [leftOppositeRight_action]
  change braidMap A.X M.X ≫ (braidMap M.X A.X ≫ actionMap (leftUnderlying M)) = _
  rw [← Category.assoc,braidMap_involutive,Category.id_comp]

theorem oppositeBimodule_rightOperator (M : Bimod A B) (i : ℤ) (a : A.X.X i) :
    (rightModuleOperator (oppositeBimodule M) i a).val =
      actionCochain (leftUnderlying M) i a := by
  apply Cochain.ext
  intro p q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (actionMap (rightAsLeft (oppositeBimodule M))).f q
      (tmul A.X M.X i p q (by omega) a v) =
    (actionMap (leftUnderlying M)).f q (tmul A.X M.X i p q (by omega) a v)
  rw [oppositeBimodule_double_action]
  rfl

theorem doubleOppositeRestriction_action (P : LeftModule (opposite (opposite A))) :
    actionMap ((restrictScalars (oppositeInvolution A).inv).obj P) = actionMap P := by
  change (𝟙 A.X ▷ P.X) ≫ actionMap P = _
  rw [id_whiskerRight,Category.id_comp]

end
end MaoLuKoszulBidual
