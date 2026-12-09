import MaoLuKoszulBidual.OppositeOperators
import MaoLuKoszulBidual.HomComparisonValues
import MaoLuKoszulFunctors.PaperInjectiveTargets

namespace MaoLuKoszulBidual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuDoubleCentralizer
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def oppositeResidueModule (ψ : E→ₐ[k]k) : LeftModule (opposite (constantAlgebra (R := k) E)) :=
  (restrictScalars (MaoLuRightActions.constantOppositeIso (R := k) (S := E)).hom).obj
    (residueDGModule ψ)

def residueDoubleHomModule (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) (ψ : E→ₐ[k]k) :
    LeftModule (dgAlgebra D) :=
  (restrictScalars (oppositeInvolution (dgAlgebra D)).inv).obj
    (homOpGradedAction (oppositeBimodule (resolutionBimodule S φ)) (oppositeResidueModule ψ)).toModule

def residueOppositeChain (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (c : Fin n) (hc : c.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector c r)=ψ s • scalarVector c r) :
    (dgAlgebra D).X ⟶ (residueDoubleHomModule S φ ψ).X :=
  leftOperatorRestriction S φ c hc ψ hscalar ≫
    (restrictionHomIso (MaoLuRightActions.constantOppositeIso (R := k) (S := E))
      (residueDGModule ψ) (resolutionExtModule S φ)).hom ≫
    moduleHomPostcomp (oppositeResidueModule ψ) (resolutionRightAsLeftIso S φ).inv

theorem residueOppositeChain_val (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (c : Fin n) (hc : c.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector c r)=ψ s • scalarVector c r)
    (r : ℤ) (a : zAlgPiece k r) :
    ((residueOppositeChain S φ c hc ψ hscalar).f r a).val =
      ((leftOperatorRestriction S φ c hc ψ hscalar).f r a).val := by
  exact (leftRightPostcomp_val (resolutionExtOpModule S φ) (oppositeResidueModule ψ) r
    ((restrictionHomIso (MaoLuRightActions.constantOppositeIso (R := k) (S := E))
      (residueDGModule ψ) (resolutionExtModule S φ)).hom.f r
        ((leftOperatorRestriction S φ c hc ψ hscalar).f r a))).trans
    (restrictionHomIso_hom_val (MaoLuRightActions.constantOppositeIso (R := k) (S := E))
      (residueDGModule ψ) (resolutionExtModule S φ) r
        ((leftOperatorRestriction S φ c hc ψ hscalar).f r a))

theorem residueOppositeChain_eval (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (c : Fin n) (hc : c.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector c r)=ψ s • scalarVector c r)
    (r : ℤ) (a : zAlgPiece k r) :
    cochainEvaluateResidueOne (vectorComplex S) r
      ((residueOppositeChain S φ c hc ψ hscalar).f r a).val = gradedCell r c a := by
  rw [residueOppositeChain_val]
  exact leftOperatorRestriction_eval S φ c hc ψ hscalar r a

theorem residueOppositeChain_isIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (c : Fin n) (hc : c.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector c r)=ψ s • scalarVector c r)
    (hI : IsIso (leftOperatorRestriction S φ c hc ψ hscalar)) :
    IsIso (residueOppositeChain S φ c hc ψ hscalar) := by
  letI := hI
  letI : IsIso (moduleHomPostcomp (oppositeResidueModule ψ) (resolutionRightAsLeftIso S φ).inv) :=
    (moduleHomCovariant (oppositeResidueModule ψ)).map_isIso (resolutionRightAsLeftIso S φ).inv
  unfold residueOppositeChain
  infer_instance

end
end MaoLuKoszulBidual
