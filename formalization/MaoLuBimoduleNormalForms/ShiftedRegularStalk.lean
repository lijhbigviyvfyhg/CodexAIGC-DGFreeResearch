import MaoLuBimoduleNormalForms.RestrictedCentralScalars
import MaoLuExactModels.RegularOrdinary
import MaoLuExactModels.OrdinaryShift

namespace MaoLuBimoduleNormalForms
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions MaoLuCentralBimod MaoLuExactModels
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

/-- Strict ordinary comparison, with the actual convention n=-p. -/
def shiftedRegularOrdinaryStalkIso (p : ℤ) :
    ordinaryComplex (shiftedRegular (R := R) (S := S) (-p))≅
      (single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S) :=
  ordinaryShiftIso (regularModule (constantAlgebra (R := R) S)) (-p)≪≫
    (shiftFunctor (CochainComplex (ModuleCat S) ℤ) (-p)).mapIso regularOrdinaryStalkIso≪≫
      (((CochainComplex.singleFunctors (ModuleCat S)).shiftIso (-p) p 0 (by omega)).app _)

theorem scalarAction_intertwines_iso {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (e : K≅L) (φ : S→ₐ[R]S) (s : S) :
    (scalarActionData K φ).action s≫e.hom=e.hom≫(scalarActionData L φ).action s := by
  rw [scalarActionData_action,scalarActionData_action]
  simp only [Linear.smul_comp,Linear.comp_smul,Category.id_comp,Category.comp_id]

/-- Actual DG bimodule identification of the reconstructed stalk with a
right-restricted shifted regular bimodule, allowing noninvertible φ. -/
def twistedStalkRestrictedShiftIso (p : ℤ) (φ : S→ₐ[R]S) :
    twistedStalk p φ≅restrictedCentral (shiftedRegular (R := R) (S := S) (-p)) φ :=
  (ordinaryBimoduleIso _ _ (shiftedRegularOrdinaryStalkIso (R := R) (S := S) p)
    (scalarAction_intertwines_iso _ φ)).symm≪≫scalarCentralBimoduleIso _ φ

end
end MaoLuBimoduleNormalForms
