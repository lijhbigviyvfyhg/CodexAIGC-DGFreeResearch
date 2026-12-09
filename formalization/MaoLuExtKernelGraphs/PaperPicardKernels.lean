import MaoLuExtKernelGraphs.RightAutomorphisms

namespace MaoLuExtKernelGraphs
open CategoryTheory MonoidalCategory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual
open MaoLuKoszulEvaluation MaoLuFullEvaluation MaoLuResidueOrbits MaoLuBimod
open MaoLuBimoduleNormalForms MaoLuCentralBimod MaoLuShiftTwists MaoLuDerivedTensor
noncomputable section
variable (k : Type) [Field k]

def originalExtKernelAutomorphism1 (x : DPic (dgAlgebra (data1 k))) : Truncated k 3 ≃ₐ[k] Truncated k 3 := by
  letI : FiniteDimensional k (Truncated k 3) := Module.Finite.of_basis (truncatedBasis k 3)
  apply regularShiftRightAutomorphism (originalDPicExtKernel1 k x)
    (dpicResidueShiftIndex1 k x) (originalDPicExtKernelShiftIso1 k x)
  intro a b h
  apply (originalExtKernelRightScalarEndEquiv1 k x).injective
  rw [originalExtKernelRightScalarEndEquiv1_apply, originalExtKernelRightScalarEndEquiv1_apply]
  exact h

def originalExtKernelAutomorphism2 (x : DPic (dgAlgebra (data2 k))) : Truncated k 4 ≃ₐ[k] Truncated k 4 := by
  letI : FiniteDimensional k (Truncated k 4) := Module.Finite.of_basis (truncatedBasis k 4)
  apply regularShiftRightAutomorphism (originalDPicExtKernel2 k x)
    (dpicResidueShiftIndex2 k x) (originalDPicExtKernelShiftIso2 k x)
  intro a b h
  apply (originalExtKernelRightScalarEndEquiv2 k x).injective
  rw [originalExtKernelRightScalarEndEquiv2_apply, originalExtKernelRightScalarEndEquiv2_apply]
  exact h

theorem originalExtKernelAutomorphism1_toAlgHom (x : DPic (dgAlgebra (data1 k))) :
    (originalExtKernelAutomorphism1 k x).toAlgHom = originalExtKernelEndomorphism1 k x := rfl

theorem originalExtKernelAutomorphism2_toAlgHom (x : DPic (dgAlgebra (data2 k))) :
    (originalExtKernelAutomorphism2 k x).toAlgHom = originalExtKernelEndomorphism2 k x := rfl

def originalExtKernelFullAutomorphismIso1 (x : DPic (dgAlgebra (data1 k))) :
    (toDerivedBimodule _ _).obj (originalDPicExtKernel1 k x) ≅
      (toDerivedBimodule _ _).obj (rightTwistedShift (originalExtKernelAutomorphism1 k x)
        (-dpicResidueShiftIndex1 k x)) := by
  change (toDerivedBimodule _ _).obj (originalDPicExtKernel1 k x) ≅
    (toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular (-dpicResidueShiftIndex1 k x))
      (originalExtKernelEndomorphism1 k x))
  exact originalExtKernelFullTwistedStalkIso1 k x ≪≫
    (toDerivedBimodule _ _).mapIso
      (twistedStalkRestrictedShiftIso (dpicResidueShiftIndex1 k x) (originalExtKernelEndomorphism1 k x))

def originalExtKernelFullAutomorphismIso2 (x : DPic (dgAlgebra (data2 k))) :
    (toDerivedBimodule _ _).obj (originalDPicExtKernel2 k x) ≅
      (toDerivedBimodule _ _).obj (rightTwistedShift (originalExtKernelAutomorphism2 k x)
        (-dpicResidueShiftIndex2 k x)) := by
  change (toDerivedBimodule _ _).obj (originalDPicExtKernel2 k x) ≅
    (toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular (-dpicResidueShiftIndex2 k x))
      (originalExtKernelEndomorphism2 k x))
  exact originalExtKernelFullTwistedStalkIso2 k x ≪≫
    (toDerivedBimodule _ _).mapIso
      (twistedStalkRestrictedShiftIso (dpicResidueShiftIndex2 k x) (originalExtKernelEndomorphism2 k x))

/-- A genuine unit in the actual Ext derived-bimodule Picard group. Its class
is proved below to be the class of the already constructed full Hom kernel. -/
def originalExtKernelDPic1 (x : DPic (dgAlgebra (data1 k))) :
    DPic (constantAlgebra (R := k) (Truncated k 3)) :=
  shiftAutPicard (Multiplicative.ofAdd (-dpicResidueShiftIndex1 k x), originalExtKernelAutomorphism1 k x)

def originalExtKernelDPic2 (x : DPic (dgAlgebra (data2 k))) :
    DPic (constantAlgebra (R := k) (Truncated k 4)) :=
  shiftAutPicard (Multiplicative.ofAdd (-dpicResidueShiftIndex2 k x), originalExtKernelAutomorphism2 k x)

theorem originalExtKernelDPic1_class (x : DPic (dgAlgebra (data1 k))) :
    (originalExtKernelDPic1 k x).val = toSkeleton ((toDerivedBimodule _ _).obj (originalDPicExtKernel1 k x)) :=
  (shiftAutPicard_class _ _).trans (congr_toSkeleton_of_iso (originalExtKernelFullAutomorphismIso1 k x)).symm

theorem originalExtKernelDPic2_class (x : DPic (dgAlgebra (data2 k))) :
    (originalExtKernelDPic2 k x).val = toSkeleton ((toDerivedBimodule _ _).obj (originalDPicExtKernel2 k x)) :=
  (shiftAutPicard_class _ _).trans (congr_toSkeleton_of_iso (originalExtKernelFullAutomorphismIso2 k x)).symm

theorem originalExtKernel1_twoSidedTilting (x : DPic (dgAlgebra (data1 k))) :
    IsTwoSidedTilting (constantAlgebra (R := k) (Truncated k 3))
      ((toDerivedBimodule _ _).obj (originalDPicExtKernel1 k x)) :=
  (derivedPicard_iff_tilting _ _).1 ⟨originalExtKernelDPic1 k x, originalExtKernelDPic1_class k x⟩

theorem originalExtKernel2_twoSidedTilting (x : DPic (dgAlgebra (data2 k))) :
    IsTwoSidedTilting (constantAlgebra (R := k) (Truncated k 4))
      ((toDerivedBimodule _ _).obj (originalDPicExtKernel2 k x)) :=
  (derivedPicard_iff_tilting _ _).1 ⟨originalExtKernelDPic2 k x, originalExtKernelDPic2_class k x⟩

end
end MaoLuExtKernelGraphs
