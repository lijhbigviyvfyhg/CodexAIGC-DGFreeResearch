import MaoLuKoszulAdjunction.DoubleOppositeCochains
import MaoLuKoszulFunctors.RegularHomEvaluation
import DGAlgebra.ModuleConeLift

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homOp_actionCochain_apply (M : Bimod A B) (N : LeftModule A)
    (i j q : ℤ) (h : j+i=q) (b : B.X.X i)
    (z : aLinearCochains N (leftUnderlying M) j) :
    (actionCochain (homOpGradedAction M N).toModule i b).v j q h z =
      moduleCochainComp z (rightModuleOperator M i b) (by omega) := by
  change (actionMap (homOpGradedAction M N).toModule).f q
    (tmul B.X _ i j q (by omega) b z) = _
  exact homOpGradedAction_tmul M N i j q (by omega) b z

def counitComparisonChainIso (M : Bimod A B) (L : LeftModule (opposite B)) :
    (strictDoubleHomModule (oppositeBimodule M) L).X ≅
      (homOpGradedAction M ((strictReverseHomFunctor M).obj (Opposite.op L))).toModule.X :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => (doubleOppositeCochainLinearEquiv M
      (homOpGradedAction (oppositeBimodule M) L).toModule r).toModuleIso) (by
        intro i j h
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        rfl)

set_option maxHeartbeats 1200000 in
theorem counitComparisonChain_linear (M : Bimod A B) (L : LeftModule (opposite B)) :
    IsALinear (M := strictDoubleHomModule (oppositeBimodule M) L)
      (N := (homOpGradedAction M ((strictReverseHomFunctor M).obj (Opposite.op L))).toModule)
      (Cochain.ofHom (counitComparisonChainIso M L).hom) := by
  intro i t hit b
  obtain rfl : t=i := by omega
  simp only [zero_mul,Int.negOnePow_zero,one_smul]
  have hs : actionCochain (strictDoubleHomModule (oppositeBimodule M) L) t b =
      actionCochain (homOpGradedAction (oppositeBimodule (oppositeBimodule M))
        (homOpGradedAction (oppositeBimodule M) L).toModule).toModule t b :=
    doubleOppositeRestriction_actionCochain _ t b
  rw [hs]
  apply Cochain.ext
  intro j q h
  rw [Cochain.comp_zero_cochain_v,Cochain.zero_cochain_comp_v,Cochain.ofHom_v]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp only [Cochain.ofHom_v,ModuleCat.comp_apply]
  change (counitComparisonChainIso M L).hom.f q
      ((actionCochain (homOpGradedAction (oppositeBimodule (oppositeBimodule M))
        (homOpGradedAction (oppositeBimodule M) L).toModule).toModule t b).v j q h z) =
    (actionCochain (homOpGradedAction M ((strictReverseHomFunctor M).obj (Opposite.op L))).toModule
      t b).v j q h ((counitComparisonChainIso M L).hom.f j z)
  rw [homOp_actionCochain_apply,homOp_actionCochain_apply]
  apply Subtype.ext
  change z.val.comp (rightModuleOperator (oppositeBimodule (oppositeBimodule M)) t b).val
      (by omega) = z.val.comp (rightModuleOperator M t b).val (by omega)
  rw [doubleOpposite_rightOperator]

def counitComparisonMap (M : Bimod A B) (L : LeftModule (opposite B)) :
    strictDoubleHomModule (oppositeBimodule M) L ⟶
      (homOpGradedAction M ((strictReverseHomFunctor M).obj (Opposite.op L))).toModule :=
  strictMapOfALinearCochain
    ⟨Cochain.ofHom (counitComparisonChainIso M L).hom,counitComparisonChain_linear M L⟩
    (δ_ofHom _)

theorem counitComparisonMap_hom (M : Bimod A B) (L : LeftModule (opposite B)) :
    (counitComparisonMap M L).hom = (counitComparisonChainIso M L).hom := by
  apply Cochain.ofHom_injective
  exact strictMapOfALinearCochain_cochain _ _

def counitComparisonIso (M : Bimod A B) (L : LeftModule (opposite B)) :
    strictDoubleHomModule (oppositeBimodule M) L ≅
      (homOpGradedAction M ((strictReverseHomFunctor M).obj (Opposite.op L))).toModule := by
  letI : IsIso (counitComparisonMap M L).hom := by
    rw [counitComparisonMap_hom]
    infer_instance
  exact moduleIsoOfUnderlying (counitComparisonMap M L)

theorem counitComparisonMap_val (M : Bimod A B) (L : LeftModule (opposite B)) (r : ℤ)
    (f : aLinearCochains (homOpGradedAction (oppositeBimodule M) L).toModule
      (leftUnderlying (oppositeBimodule (oppositeBimodule M))) r) :
    ((counitComparisonMap M L).hom.f r f).val = f.val := by
  rw [counitComparisonMap_hom]
  rfl

end
end MaoLuKoszulAdjunction
