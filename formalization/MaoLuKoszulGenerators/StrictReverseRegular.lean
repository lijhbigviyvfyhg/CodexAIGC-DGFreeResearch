import MaoLuKoszulGenerators.DoubleOppositeUnderlying
import MaoLuKoszulAdjunction.StrictAdjunction

namespace MaoLuKoszulGenerators
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulAdjunction
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def strictReverseRegularIso (M : Bimod A B) :
    (strictReverseHomFunctor M).obj (Opposite.op (regularModule (opposite B))) ≅ leftUnderlying M :=
  (restrictScalars (oppositeInvolution A).inv).mapIso (homOpRegularEvaluationIso (oppositeBimodule M)) ≪≫
    doubleOppositeUnderlyingIso M

theorem strictReverseRegularIso_hom (M : Bimod A B) :
    (strictReverseRegularIso M).hom.hom = regularHomEvaluationChain (leftUnderlying (oppositeBimodule M)) := by
  change regularHomEvaluationChain (leftUnderlying (oppositeBimodule M)) ≫ 𝟙 M.X = _
  exact Category.comp_id _

theorem strictReverseRegularIso_inv_evaluate (M : Bimod A B) (j : ℤ) (m : M.X.X j) :
    regularHomEvaluate (leftUnderlying (oppositeBimodule M)) j
      ((strictReverseRegularIso M).inv.hom.f j m) = m := by
  have hc := congrArg Mod_.Hom.hom (strictReverseRegularIso M).inv_hom_id
  change (strictReverseRegularIso M).inv.hom ≫ (strictReverseRegularIso M).hom.hom = 𝟙 M.X at hc
  rw [strictReverseRegularIso_hom] at hc
  have hv := congrArg (fun f => f.f j m) hc
  change regularHomEvaluate (leftUnderlying (oppositeBimodule M)) j
    ((strictReverseRegularIso M).inv.hom.f j m) = m at hv
  exact hv

end
end MaoLuKoszulGenerators
