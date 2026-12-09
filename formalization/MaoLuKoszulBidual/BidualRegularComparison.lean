import MaoLuKoszulBidual.BidualNaturality
import MaoLuKoszulBidual.RegularCochainValues
import MaoLuKoszulFunctors.RegularHomEvaluation

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def oppositeLeftActionLinear (M : Bimod A B) (r : ℤ) :
    A.X.X r →ₗ[R] aLinearCochains (leftUnderlying (oppositeBimodule M))
      (leftUnderlying (oppositeBimodule M)) r where
  toFun := rightModuleOperator (oppositeBimodule M) r
  map_add' a b := rightModuleOperator_add (oppositeBimodule M) r a b
  map_smul' c a := rightModuleOperator_smul (oppositeBimodule M) r c a

def oppositeLeftActionChain (M : Bimod A B) :
    A.X ⟶ moduleHomComplex (leftUnderlying (oppositeBimodule M))
      (leftUnderlying (oppositeBimodule M)) where
  f r := ModuleCat.ofHom (oppositeLeftActionLinear M r)
  comm' r q h := by
    have hq : q=r+1 := h.symm
    subst q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    exact rightModuleOperator_d (oppositeBimodule M) r a

def regularHomEvaluationPrecompIso (M : Bimod A B) :
    moduleHomComplex (leftUnderlying (oppositeBimodule M))
        (leftUnderlying (oppositeBimodule M)) ≅ (strictDoubleHomModule M (regularModule A)).X :=
  ((Functor.flip (moduleHomFunctor (opposite B))).obj (leftUnderlying (oppositeBimodule M))).mapIso
    (homOpRegularEvaluationIso M).op

theorem bidualRegular_factor (M : Bimod A B) :
    oppositeLeftActionChain M ≫ (regularHomEvaluationPrecompIso M).hom =
      (bidualEvaluation M (regularModule A)).hom := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  apply Cochain.ext
  intro j q h
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change ((Cochain.ofHom (homOpRegularEvaluation M).hom).comp
      (rightModuleOperator (oppositeBimodule M) r a).val (zero_add r)).v j q h z =
    (r*j).negOnePow • z.val.v r q (by omega) a
  rw [Cochain.comp_v _ _ (zero_add r) j j q (add_zero j) h,
    oppositeBimodule_rightOperator]
  change homogeneousAction (leftUnderlying M) r j q (by omega) a
      (regularHomEvaluate (leftUnderlying M) j z) = _
  exact (signed_regularCochain_value (leftUnderlying M) (by omega) z a).symm

theorem bidualEvaluation_regular_quasiIso (M : Bimod A B)
    (hM : QuasiIso (oppositeLeftActionChain M)) :
    IsQuasiIso (bidualEvaluation M (regularModule A)) := by
  letI := hM
  have h := DGAlgebra.quasiIso_comp (oppositeLeftActionChain M) (regularHomEvaluationPrecompIso M).hom
  rwa [bidualRegular_factor] at h

end
end MaoLuKoszulBidual
