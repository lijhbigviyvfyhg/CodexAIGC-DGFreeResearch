import MaoLuKoszulBimodules.KoszulBimodule
import MaoLuKoszulDual.KoszulDualFormality

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuDual
open CochainComplex.HomComplex
open MaoLuDG MaoLuResolution MaoLuExt MaoLuBimod MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def resolutionEndRepresentation (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) :
    constantAlgebra (R := k) E⟶endDG (vectorModule S) :=
  constantAlgebraMap φ ≫ endInclusion S

theorem resolution_right_cochain (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) (s : E) :
    rightModuleOperator (resolutionBimodule S φ) 0 (scalarElement s)=endInclusionLinear S (φ s) := by
  rw [endInclusionLinear_cochain]
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  have hq : q=p := by omega
  cases hq
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change (rightOperator (resolutionBimodule S φ) 0 (scalarElement s)).v p p (add_zero p) v=
    (zeroEndCochain S (φ s)).val.v p p (add_zero p) v
  rw [rightOperator_v,opLeftElem]
  simp only [zero_mul,Int.negOnePow_zero,one_smul]
  rw [resolutionBimodule_right]
  apply Subtype.ext
  exact (zeroEndCochain_value S (φ s) p v).symm

theorem resolutionEndRepresentation_zero (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) (s : E) :
    (resolutionEndRepresentation S φ).hom.f 0 (scalarElement s)=
      rightModuleOperator (resolutionBimodule S φ) 0 (scalarElement s) := by
  change endInclusionLinear S (φ s)=_
  exact (resolution_right_cochain S φ s).symm

theorem koszulEndRepresentation1_quasiIso (k : Type) [CommRing k] [Nontrivial k] :
    QuasiIso (resolutionEndRepresentation (semiFree1 k) (zeroEndPresentation1 k).toAlgHom).hom :=
  koszulDualFormality1_quasiIso k

theorem koszulEndRepresentation2_quasiIso (k : Type) [CommRing k] [Nontrivial k] :
    QuasiIso (resolutionEndRepresentation (semiFree2 k) (zeroEndPresentation2 k).toAlgHom).hom :=
  koszulDualFormality2_quasiIso k

end
end MaoLuKoszulBimodules
