import MaoLuDoubleCentralizer.DoubleCentralizerMap
import MaoLuDoubleCentralizer.HomFromResidue

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuConstantModules MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

theorem unitLinear_residueOne (i : Fin n) :
    unitLinear i 0 (residueOne (k := k))=basisVector i := by
  apply Subtype.ext
  funext j
  simp [unitLinear,residueOne,scalarVector,basisVector,cell]

theorem coefficient_gradedCell_self (r : ℤ) (i : Fin n) (a : zAlgPiece k r) :
    coefficient r i (gradedCell r i a)=a := by
  apply Subtype.ext
  simp [coefficient,gradedCell,cell]

theorem leftOperator_precomp_eval (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (i : Fin n) (hi : i.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (c : k), (φ s).val (scalarVector i c)=ψ s • scalarVector i c)
    (r : ℤ) (a : zAlgPiece k r) :
    cochainEvaluateResidueOne (vectorComplex S) r
      (((moduleHomPrecomp (resolutionExtUnitDG S φ i hi ψ hscalar)
        (resolutionExtModule S φ)).f r (resolutionLeftOperator S φ r a)).val)=
      gradedCell r i a := by
  change ((Cochain.ofHom (unitChain S i hi)).comp (actionCochain (vectorModule S) r a)
    (zero_add r)).v 0 r (zero_add r) residueOne=gradedCell r i a
  rw [Cochain.comp_v _ _ (zero_add r) 0 0 r (add_zero 0) (zero_add r)]
  change homogeneousAction (vectorModule S) r 0 r (add_zero r) a
    (unitLinear i 0 residueOne)=gradedCell r i a
  exact (congrArg (homogeneousAction (vectorModule S) r 0 r (add_zero r) a)
    (unitLinear_residueOne i)).trans (vector_action_basis S r i a)

end
end MaoLuDoubleCentralizer
