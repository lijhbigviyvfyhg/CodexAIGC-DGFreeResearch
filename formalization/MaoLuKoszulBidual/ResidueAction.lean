import MaoLuKoszulBidual.ResidueOppositeComparison
import MaoLuKoszulBidual.UnitCochainComposition

namespace MaoLuKoszulBidual
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuDoubleCentralizer
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

theorem residueDoubleHom_action_eval (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (ψ : E→ₐ[k]k) (i j q : ℤ) (h : i+j=q) (a : zAlgPiece k i)
    (f : (residueDoubleHomModule S φ ψ).X.X j) :
    cochainEvaluateResidueOne (vectorComplex S) q
      ((actionComponent (residueDoubleHomModule S φ ψ) i j q h) (a ⊗ₜ[k] f)).val =
    homogeneousAction (vectorModule S) i j q h a
      (cochainEvaluateResidueOne (vectorComplex S) j f.val) := by
  change cochainEvaluateResidueOne (vectorComplex S) q
    (((actionMap ((restrictScalars (oppositeInvolution (dgAlgebra D)).inv).obj
      (homOpGradedAction (oppositeBimodule (resolutionBimodule S φ))
        (oppositeResidueModule ψ)).toModule)).f q
      (tmul (dgAlgebra D).X _ i j q h a f)).val) = _
  rw [doubleOppositeRestriction_action]
  have he := homOpGradedAction_tmul (oppositeBimodule (resolutionBimodule S φ))
    (oppositeResidueModule ψ) i j q h a f
  apply (congrArg (fun z : aLinearCochains (oppositeResidueModule ψ)
    (leftUnderlying (oppositeBimodule (resolutionBimodule S φ))) q =>
      cochainEvaluateResidueOne (vectorComplex S) q z.val) he).trans
  change cochainEvaluateResidueOne (vectorComplex S) q
    (f.val.comp (rightModuleOperator (oppositeBimodule (resolutionBimodule S φ)) i a).val
      (by omega)) = _
  rw [residueEvaluate_comp h,oppositeBimodule_rightOperator]
  rfl

theorem residueOppositeChain_linear (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (c : Fin n) (hc : c.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector c r)=ψ s • scalarVector c r) :
    letI : Mod_Class (dgAlgebra D).X (dgAlgebra D).X := (regularModule (dgAlgebra D)).mod
    letI : Mod_Class (dgAlgebra D).X (residueDoubleHomModule S φ ψ).X :=
      (residueDoubleHomModule S φ ψ).mod
    IsMod_Hom (dgAlgebra D).X (residueOppositeChain S φ c hc ψ hscalar) := by
  letI : Mod_Class (dgAlgebra D).X (dgAlgebra D).X := (regularModule (dgAlgebra D)).mod
  letI : Mod_Class (dgAlgebra D).X (residueDoubleHomModule S φ ψ).X :=
    (residueDoubleHomModule S φ ψ).mod
  apply (isModHom_iff_actionComponent (M := regularModule (dgAlgebra D))
    (N := residueDoubleHomModule S φ ψ) _).2
  intro i j q h
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  change (residueOppositeChain S φ c hc ψ hscalar).f q
      (mulElem (dgAlgebra D) i j q h a b) =
    actionComponent (residueDoubleHomModule S φ ψ) i j q h
      (a ⊗ₜ[k] (residueOppositeChain S φ c hc ψ hscalar).f j b)
  apply Subtype.ext
  apply cochainFromResidue_ext (K := vectorComplex S)
  rw [residueOppositeChain_eval,residueDoubleHom_action_eval,residueOppositeChain_eval]
  exact (vectorAction_gradedCell S i j q h c a b).symm

def residueSocleModuleMap (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (c : Fin n) (hc : c.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector c r)=ψ s • scalarVector c r) :
    regularModule (dgAlgebra D) ⟶ residueDoubleHomModule S φ ψ :=
  Mod_.Hom.mk' (residueOppositeChain S φ c hc ψ hscalar)
    (residueOppositeChain_linear S φ c hc ψ hscalar).smul_hom

end
end MaoLuKoszulBidual
