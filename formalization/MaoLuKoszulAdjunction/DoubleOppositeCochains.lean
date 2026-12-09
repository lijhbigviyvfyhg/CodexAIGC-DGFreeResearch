import MaoLuKoszulAdjunction.ReverseFunctor

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem doubleOppositeLeft_actionCochain (M : Bimod A B) (i : ℤ) (a : A.X.X i) :
    actionCochain (leftUnderlying (oppositeBimodule (oppositeBimodule M))) i a =
      actionCochain (leftUnderlying M) i a := by
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (actionMap (rightAsLeft (oppositeBimodule M))).f q
    (tmul A.X M.X i j q (by omega) a z) =
      (actionMap (leftUnderlying M)).f q (tmul A.X M.X i j q (by omega) a z)
  rw [oppositeBimodule_double_action]
  rfl

theorem doubleOppositeRestriction_actionCochain (P : LeftModule (opposite (opposite A)))
    (i : ℤ) (a : A.X.X i) :
    actionCochain ((restrictScalars (oppositeInvolution A).inv).obj P) i a =
      actionCochain P i a := by
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (actionMap ((restrictScalars (oppositeInvolution A).inv).obj P)).f q
      (tmul A.X P.X i j q (by omega) a z) =
    (actionMap P).f q (tmul A.X P.X i j q (by omega) a z)
  rw [doubleOppositeRestriction_action]
  rfl

set_option maxHeartbeats 1200000 in
theorem doubleOppositeCochain_linear_iff (M : Bimod A B)
    (P : LeftModule (opposite (opposite A))) {r : ℤ} (f : Cochain P.X M.X r) :
    IsALinear (M := P) (N := leftUnderlying (oppositeBimodule (oppositeBimodule M))) f ↔
      IsALinear (M := (restrictScalars (oppositeInvolution A).inv).obj P)
        (N := leftUnderlying M) f := by
  constructor
  · intro hf i t h a
    have he := hf i t h a
    rw [doubleOppositeLeft_actionCochain M i a,← doubleOppositeRestriction_actionCochain P i a] at he
    exact he
  · intro hf i t h a
    have he := hf i t h a
    rw [doubleOppositeRestriction_actionCochain P i a,← doubleOppositeLeft_actionCochain M i a] at he
    exact he

def doubleOppositeCochainLinearEquiv (M : Bimod A B)
    (P : LeftModule (opposite (opposite A))) (r : ℤ) :
    aLinearCochains P (leftUnderlying (oppositeBimodule (oppositeBimodule M))) r ≃ₗ[R]
      aLinearCochains ((restrictScalars (oppositeInvolution A).inv).obj P) (leftUnderlying M) r where
  toFun f := ⟨f.val,(doubleOppositeCochain_linear_iff M P f.val).1 f.property⟩
  invFun f := ⟨f.val,(doubleOppositeCochain_linear_iff M P f.val).2 f.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem doubleOpposite_rightOperator (M : Bimod A B) (i : ℤ) (b : B.X.X i) :
    (rightModuleOperator (oppositeBimodule (oppositeBimodule M)) i b).val =
      (rightModuleOperator M i b).val :=
  oppositeBimodule_rightOperator (oppositeBimodule M) i b

end
end MaoLuKoszulAdjunction
