import MaoLuDoubleCentralizer.LeftOperatorEvaluation

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuConstantModules MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def leftOperatorRestriction (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (c : k), (φ s).val (scalarVector i c)=ψ s • scalarVector i c) :
    (dgAlgebra D).X⟶moduleHomComplex (residueDGModule ψ) (resolutionExtModule S φ) :=
  doubleCentralizerChain S φ≫moduleHomPrecomp (resolutionExtUnitDG S φ i hi ψ hscalar) _

theorem leftOperatorRestriction_eval (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (c : k), (φ s).val (scalarVector i c)=ψ s • scalarVector i c)
    (r : ℤ) (a : zAlgPiece k r) :
    cochainEvaluateResidueOne (vectorComplex S) r
      (((leftOperatorRestriction S φ i hi ψ hscalar).f r a).val)=gradedCell r i a :=
  leftOperator_precomp_eval S φ i hi ψ hscalar r a

theorem leftOperatorRestriction_coordinate (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (c : k), (φ s).val (scalarVector i c)=ψ s • scalarVector i c)
    (r : ℤ) (a : zAlgPiece k r) :
    coefficient r i (cochainEvaluateResidueOne (vectorComplex S) r
      (((leftOperatorRestriction S φ i hi ψ hscalar).f r a).val))=a :=
  (congrArg (coefficient r i) (leftOperatorRestriction_eval S φ i hi ψ hscalar r a)).trans
    (coefficient_gradedCell_self r i a)

theorem leftOperatorRestriction_bijective (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (c : k), (φ s).val (scalarVector i c)=ψ s • scalarVector i c)
    (r : ℤ)
    (hsocle : ∀ f : aLinearCochains (residueDGModule ψ) (resolutionExtModule S φ) r,
      cochainEvaluateResidueOne (vectorComplex S) r f.val=
        gradedCell r i (coefficient r i (cochainEvaluateResidueOne (vectorComplex S) r f.val))) :
    Function.Bijective ((leftOperatorRestriction S φ i hi ψ hscalar).f r) := by
  constructor
  · intro a b hab
    exact (leftOperatorRestriction_coordinate S φ i hi ψ hscalar r a).symm.trans
      ((congrArg (fun f => coefficient r i
        (cochainEvaluateResidueOne (vectorComplex S) r f.val)) hab).trans
        (leftOperatorRestriction_coordinate S φ i hi ψ hscalar r b))
  · intro f
    refine ⟨coefficient r i (cochainEvaluateResidueOne (vectorComplex S) r f.val),?_⟩
    apply Subtype.ext
    apply cochainFromResidue_ext (K := vectorComplex S)
    exact (leftOperatorRestriction_eval S φ i hi ψ hscalar r _).trans (hsocle f).symm

theorem leftOperatorRestriction_isIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (c : k), (φ s).val (scalarVector i c)=ψ s • scalarVector i c)
    (hsocle : ∀ (r : ℤ) (f : aLinearCochains (residueDGModule ψ) (resolutionExtModule S φ) r),
      cochainEvaluateResidueOne (vectorComplex S) r f.val=
        gradedCell r i (coefficient r i (cochainEvaluateResidueOne (vectorComplex S) r f.val))) :
    IsIso (leftOperatorRestriction S φ i hi ψ hscalar) := by
  letI (r : ℤ) : IsIso ((leftOperatorRestriction S φ i hi ψ hscalar).f r) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      (leftOperatorRestriction_bijective S φ i hi ψ hscalar r (hsocle r))
  exact HomologicalComplex.Hom.isIso_of_components _

end
end MaoLuDoubleCentralizer
