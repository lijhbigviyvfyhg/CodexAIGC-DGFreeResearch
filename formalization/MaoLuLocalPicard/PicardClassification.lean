import MaoLuLocalPicard.AutomorphismNormalForms
import MaoLuShiftTwists.MatrixEmbeddings

namespace MaoLuLocalPicard
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuRightActions MaoLuCentralBimod MaoLuDerivedTensor MaoLuShiftTwists MaoLuInvariants MaoLu41
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem shiftAutPicard_surjective_of_normal_forms
    (hform : ∀ (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S)),
      IsTwoSidedTilting (constantAlgebra S) P →
        ∃ n : ℤ, ∃ σ : S≃ₐ[k]S, Nonempty (P≅(toDerivedBimodule _ _).obj (rightTwistedShift σ n))) :
    Function.Surjective (shiftAutPicard (k := k) (S := S)) := by
  intro x
  obtain ⟨n,σ,⟨e⟩⟩ := hform _ (derivedPicard_rep_tilting (constantAlgebra S) x)
  refine ⟨(Multiplicative.ofAdd n,σ),?_⟩
  apply Units.ext
  exact (shiftAutPicard_class n σ).trans ((congr_toSkeleton_of_iso e).symm.trans (skeleton_out_class _))

theorem truncated3_shiftAutPicard_surjective :
    Function.Surjective (shiftAutPicard (k := k) (S := MaoLuExt.Truncated k 3)) :=
  shiftAutPicard_surjective_of_normal_forms truncated3_every_tilting_automorphism_normal_form

theorem truncated4_shiftAutPicard_surjective :
    Function.Surjective (shiftAutPicard (k := k) (S := MaoLuExt.Truncated k 4)) :=
  shiftAutPicard_surjective_of_normal_forms truncated4_every_tilting_automorphism_normal_form

def truncated3DPicAutEquiv :
    (Multiplicative ℤ × ((MaoLuExt.Truncated k 3)≃ₐ[k](MaoLuExt.Truncated k 3)))≃*
      DPic (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) :=
  MulEquiv.ofBijective (shiftAutPicard (k := k) (S := MaoLuExt.Truncated k 3))
    ⟨shiftAutPicard_injective,truncated3_shiftAutPicard_surjective⟩

def truncated4DPicAutEquiv :
    (Multiplicative ℤ × ((MaoLuExt.Truncated k 4)≃ₐ[k](MaoLuExt.Truncated k 4)))≃*
      DPic (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) :=
  MulEquiv.ofBijective (shiftAutPicard (k := k) (S := MaoLuExt.Truncated k 4))
    ⟨shiftAutPicard_injective,truncated4_shiftAutPicard_surjective⟩

variable (k)

theorem shiftMatrix1_surjective : Function.Surjective (shiftMatrix1 k) := by
  intro x
  obtain ⟨⟨z,σ⟩,h⟩ := truncated3_shiftAutPicard_surjective x
  refine ⟨(z,(truncatedAut1 k).symm σ),?_⟩
  change shiftAutPicard (z,(truncatedAut1 k) ((truncatedAut1 k).symm σ))=x
  rw [(truncatedAut1 k).apply_symm_apply]
  exact h

theorem shiftMatrix2_surjective : Function.Surjective (shiftMatrix2 k) := by
  intro x
  obtain ⟨⟨z,σ⟩,h⟩ := truncated4_shiftAutPicard_surjective x
  refine ⟨(z,(truncatedAut2 k).symm σ),?_⟩
  change shiftAutPicard (z,(truncatedAut2 k) ((truncatedAut2 k).symm σ))=x
  rw [(truncatedAut2 k).apply_symm_apply]
  exact h

/-- Classification of the ACTUAL derived Picard group, using the previously
defined graph/shift group homomorphism and its newly proved surjectivity. -/
def truncated3DPicMatrixEquiv : (Multiplicative ℤ × G1 k)≃*DPic (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) :=
  MulEquiv.ofBijective (shiftMatrix1 k) ⟨shiftMatrix1_injective k,shiftMatrix1_surjective k⟩

def truncated4DPicMatrixEquiv : (Multiplicative ℤ × G2 k)≃*DPic (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) :=
  MulEquiv.ofBijective (shiftMatrix2 k) ⟨shiftMatrix2_injective k,shiftMatrix2_surjective k⟩

end
end MaoLuLocalPicard
