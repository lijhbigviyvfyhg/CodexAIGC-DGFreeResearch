import MaoLuKoszulBidual.BidualDifferential

namespace MaoLuKoszulBidual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem strictDoubleHom_action_val (M : Bimod A B) (N : LeftModule A)
    (i j q : ℤ) (h : i+j=q) (a : A.X.X i) (w : (strictDoubleHomModule M N).X.X j) :
    ((actionComponent (strictDoubleHomModule M N) i j q h) (a ⊗ₜ[R] w)).val =
      w.val.comp (actionCochain (leftUnderlying M) i a) (by omega) := by
  change (((actionMap ((restrictScalars (oppositeInvolution A).inv).obj
    (homOpGradedAction (oppositeBimodule M) (homOpGradedAction M N).toModule).toModule)).f q
      (tmul A.X _ i j q h a w))).val = _
  rw [doubleOppositeRestriction_action]
  have he := homOpGradedAction_tmul (oppositeBimodule M)
    (homOpGradedAction M N).toModule i j q h a w
  apply (congrArg (fun z : aLinearCochains (homOpGradedAction M N).toModule
    (leftUnderlying (oppositeBimodule M)) q => z.val) he).trans
  change w.val.comp (rightModuleOperator (oppositeBimodule M) i a).val (by omega) = _
  rw [oppositeBimodule_rightOperator]

theorem bidualEvaluationChain_linear (M : Bimod A B) (N : LeftModule A) :
    letI : Mod_Class A.X (strictDoubleHomModule M N).X := (strictDoubleHomModule M N).mod
    IsMod_Hom A.X (bidualEvaluationChain M N) := by
  letI : Mod_Class A.X (strictDoubleHomModule M N).X := (strictDoubleHomModule M N).mod
  apply (isModHom_iff_actionComponent (M := N) (N := strictDoubleHomModule M N) _).2
  intro i j q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a x
  change bidualValue M N q (homogeneousAction N i j q h a x) =
    actionComponent (strictDoubleHomModule M N) i j q h (a ⊗ₜ[R] bidualValue M N j x)
  apply Subtype.ext
  rw [strictDoubleHom_action_val]
  apply Cochain.ext
  intro t v htv
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [Cochain.comp_v _ _ (by omega) t (j+t) v (by omega) (by omega)]
  change (q*t).negOnePow • z.val.v q v (by omega) (homogeneousAction N i j q h a x) =
    homogeneousAction (leftUnderlying M) i (j+t) v (by omega) a
      ((j*t).negOnePow • z.val.v j (j+t) (by omega) x)
  have hz := Cochain.congr_v (z.property i (i+t) rfl a) j v (by omega)
  rw [Cochain.comp_v _ _ rfl j q v (by omega) (by omega),Cochain.units_smul_v,
    Cochain.comp_v _ _ (by omega) j (j+t) v rfl (by omega)] at hz
  have hz' := congrArg (fun f : N.X.X j ⟶ M.X.X v => f x) hz
  change z.val.v q v (by omega) (homogeneousAction N i j q h a x) =
    (t*i).negOnePow • homogeneousAction (leftUnderlying M) i (j+t) v (by omega) a
      (z.val.v j (j+t) (by omega) x) at hz'
  rw [hz',homogeneousAction_units_right,smul_smul]
  have hs : (q*t).negOnePow * (t*i).negOnePow = (j*t).negOnePow := by
    rw [← h,add_mul,Int.negOnePow_add,mul_comm t i,mul_assoc,
      mul_comm (j*t).negOnePow (i*t).negOnePow,← mul_assoc,Int.units_mul_self,one_mul]
  rw [hs]

def bidualEvaluation (M : Bimod A B) (N : LeftModule A) : N ⟶ strictDoubleHomModule M N :=
  Mod_.Hom.mk' (bidualEvaluationChain M N) (bidualEvaluationChain_linear M N).smul_hom

end
end MaoLuKoszulBidual
