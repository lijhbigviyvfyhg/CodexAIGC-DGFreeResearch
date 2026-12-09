import MaoLuKoszulFunctors.RegularHomValues

namespace MaoLuKoszulFunctors
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem regularHomEvaluate_d (N : LeftModule A) (r : ℤ)
    (f : aLinearCochains (regularModule A) N r) :
    regularHomEvaluate N (r+1) (moduleHomDifferential (regularModule A) N r (r+1) f) =
      N.X.d r (r+1) (regularHomEvaluate N r f) := by
  change (δ r (r+1) f.val).v 0 (r+1) (zero_add (r+1)) (unitElem A) = _
  rw [δ_v r (r+1) rfl _ 0 (r+1) (by omega) r 1 (by omega) (by omega)]
  change N.X.d r (r+1) (f.val.v 0 r (zero_add r) (unitElem A)) +
    (r+1).negOnePow • f.val.v 1 (r+1) (by omega) (A.X.d 0 1 (unitElem A)) = _
  rw [unitElem_closed,map_zero,smul_zero,add_zero]
  rfl

def regularHomEvaluationChain (N : LeftModule A) :
    moduleHomComplex (regularModule A) N ⟶ N.X where
  f r := ModuleCat.ofHom (regularHomEvaluate N r)
  comm' p q h := by
    have hq : q=p+1 := h.symm
    subst q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    exact (regularHomEvaluate_d N p f).symm

theorem regularHomEvaluationChain_isIso (N : LeftModule A) :
    IsIso (regularHomEvaluationChain N) := by
  letI (r : ℤ) : IsIso ((regularHomEvaluationChain N).f r) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (regularHomValueEquiv N r).bijective
  exact HomologicalComplex.Hom.isIso_of_components _

theorem homOpRegularEvaluation_linear (M : Bimod A B) :
    letI : Mod_Class (opposite B).X (moduleHomComplex (regularModule A) (leftUnderlying M)) :=
      (homOpGradedAction M (regularModule A)).toModule.mod
    letI : Mod_Class (opposite B).X (leftUnderlying M).X := (rightAsLeft M).mod
    IsMod_Hom (opposite B).X
      (regularHomEvaluationChain (leftUnderlying M)) := by
  letI : Mod_Class (opposite B).X (moduleHomComplex (regularModule A) (leftUnderlying M)) :=
    (homOpGradedAction M (regularModule A)).toModule.mod
  letI : Mod_Class (opposite B).X (leftUnderlying M).X := (rightAsLeft M).mod
  apply (isModHom_iff_actionComponent
    (M := (homOpGradedAction M (regularModule A)).toModule)
    (N := rightAsLeft M) _).2
  intro i j q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro b z
  rw [GradedAction.actionComponent_toModule]
  change regularHomEvaluate (leftUnderlying M) q
      (moduleCochainComp z (rightModuleOperator M i b) (by omega)) =
    (rightModuleOperator M i b).val.v j q (by omega)
      (regularHomEvaluate (leftUnderlying M) j z)
  change (z.val.comp (rightModuleOperator M i b).val (by omega)).v
    0 q (zero_add q) (unitElem A) = _
  rw [Cochain.comp_v _ _ (by omega) 0 j q (by omega) (by omega)]
  rfl

/-- Evaluation at the actual algebra unit is an isomorphism of DG modules
over the full opposite algebra. -/
def homOpRegularEvaluation (M : Bimod A B) :
    (homOpGradedAction M (regularModule A)).toModule ⟶ rightAsLeft M :=
  Mod_.Hom.mk' (regularHomEvaluationChain (leftUnderlying M))
    (homOpRegularEvaluation_linear M).smul_hom

def moduleIsoOfUnderlying {C : DGAlgebra.Algebra R} {P Q : LeftModule C}
    (f : P ⟶ Q) [IsIso f.hom] : P ≅ Q where
  hom := f
  inv := by
    letI : IsMod_Hom C.X (asIso f.hom).hom := f.isMod_Hom
    exact ⟨(asIso f.hom).inv⟩
  hom_inv_id := by
    apply Mod_.hom_ext
    exact (asIso f.hom).hom_inv_id
  inv_hom_id := by
    apply Mod_.hom_ext
    exact (asIso f.hom).inv_hom_id

def homOpRegularEvaluationIso (M : Bimod A B) :
    (homOpGradedAction M (regularModule A)).toModule ≅ rightAsLeft M := by
  letI : IsIso (homOpRegularEvaluation M).hom :=
    regularHomEvaluationChain_isIso (leftUnderlying M)
  exact moduleIsoOfUnderlying (homOpRegularEvaluation M)

theorem homOpRegularEvaluation_isIso (M : Bimod A B) :
    IsIso (homOpRegularEvaluation M) := by
  change IsIso (homOpRegularEvaluationIso M).hom
  infer_instance

end
end MaoLuKoszulFunctors
