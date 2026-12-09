import MaoLuKoszulBidual.HomComparisonValues
import MaoLuKoszulBidual.LeftRightEndComplex
import MaoLuKoszulBidual.BidualRegularComparison
import MaoLuKoszulFunctors.KoszulRegularImages
import MaoLuDoubleCentralizer.PaperDoubleCentralizer

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuDoubleCentralizer
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def resolutionEndOppositeIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    moduleHomComplex (resolutionExtModule S φ) (resolutionExtModule S φ) ≅
      moduleHomComplex (leftUnderlying (oppositeBimodule (resolutionBimodule S φ)))
        (leftUnderlying (oppositeBimodule (resolutionBimodule S φ))) :=
  restrictionHomIso (MaoLuRightActions.constantOppositeIso (R := k) (S := E))
    (resolutionExtModule S φ) (resolutionExtModule S φ) ≪≫
    leftRightEndComplexIso (resolutionExtOpModule S φ)

theorem resolutionEndOppositeIso_val (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (r : ℤ) (f : aLinearCochains (resolutionExtModule S φ) (resolutionExtModule S φ) r) :
    ((resolutionEndOppositeIso S φ).hom.f r f).val = f.val := by
  exact (leftRightEndComplexIso_val (resolutionExtOpModule S φ) r
    ((restrictionHomIso (MaoLuRightActions.constantOppositeIso (R := k) (S := E))
      (resolutionExtModule S φ) (resolutionExtModule S φ)).hom.f r f)).trans
      (restrictionHomIso_hom_val (MaoLuRightActions.constantOppositeIso (R := k) (S := E))
        (resolutionExtModule S φ) (resolutionExtModule S φ) r f)

theorem oppositeLeftAction_resolution (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    oppositeLeftActionChain (resolutionBimodule S φ) =
      doubleCentralizerChain S φ ≫ (resolutionEndOppositeIso S φ).hom := by
  apply HomologicalComplex.Hom.ext
  funext r
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact (oppositeBimodule_rightOperator (resolutionBimodule S φ) r a).trans
    (resolutionEndOppositeIso_val S φ r (resolutionLeftOperator S φ r a)).symm

theorem oppositeLeftAction_resolution_quasiIso (S : FiniteSemiFree D n)
    (φ : E→ₐ[k]zeroEnd S) (h : QuasiIso (doubleCentralizerChain S φ)) :
    QuasiIso (oppositeLeftActionChain (resolutionBimodule S φ)) := by
  letI := h
  rw [oppositeLeftAction_resolution]
  exact DGAlgebra.quasiIso_comp (doubleCentralizerChain S φ) (resolutionEndOppositeIso S φ).hom

end
end MaoLuKoszulBidual
