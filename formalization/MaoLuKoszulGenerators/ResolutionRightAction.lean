import MaoLuKoszulGenerators.RightActionUnit
import MaoLuKoszulBimodules.EndRepresentation

namespace MaoLuKoszulGenerators
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules MaoLuConstantModules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
  {D : DGData k} {n : ℕ}

/-- The full opposite-Ext-linear canonical map has exactly the actual
End DG formality map as its underlying chain map. -/
theorem resolutionRightActionUnit_hom (S : FiniteSemiFree D n) (φ : E →ₐ[k] zeroEnd S) :
    (rightActionUnit (resolutionBimodule S φ)).hom = (resolutionEndRepresentation S φ).hom := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  by_cases hq : q = 0
  · subst q
    have hb : b = scalarElement b.val := by apply Subtype.ext; rfl
    rw [hb,rightActionUnit_value]
    exact (resolutionEndRepresentation_zero S φ b.val).symm
  · have hb : b = 0 := zeroPiece_eq_zero E q hq b
    simp only [hb,map_zero]

theorem koszulRightActionUnit1_quasiIso (k : Type) [CommRing k] [Nontrivial k] :
    IsQuasiIso (rightActionUnit (koszulBimodule1 k)) := by
  change QuasiIso (rightActionUnit (resolutionBimodule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom)).hom
  rw [resolutionRightActionUnit_hom]
  exact koszulEndRepresentation1_quasiIso k

theorem koszulRightActionUnit2_quasiIso (k : Type) [CommRing k] [Nontrivial k] :
    IsQuasiIso (rightActionUnit (koszulBimodule2 k)) := by
  change QuasiIso (rightActionUnit (resolutionBimodule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom)).hom
  rw [resolutionRightActionUnit_hom]
  exact koszulEndRepresentation2_quasiIso k

end
end MaoLuKoszulGenerators
