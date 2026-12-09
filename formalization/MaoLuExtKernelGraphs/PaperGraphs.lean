import MaoLuExtKernelGraphs.GraphNormalForms
import MaoLuExtKernelGraphs.DerivedTensorEvaluation

namespace MaoLuExtKernelGraphs
open CategoryTheory MonoidalCategory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
open MaoLuKoszulEvaluation MaoLuFullEvaluation MaoLuResidueOrbits MaoLuBimod
noncomputable section
variable (k : Type) [Field k]

def originalExtKernelEndomorphism1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    Truncated k 3 →ₐ[k] Truncated k 3 :=
  regularShiftRightEndomorphism (originalDPicExtKernel1 k x)
    (dpicResidueShiftIndex1 k x) (originalDPicExtKernelShiftIso1 k x)

def originalExtKernelEndomorphism2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    Truncated k 4 →ₐ[k] Truncated k 4 :=
  regularShiftRightEndomorphism (originalDPicExtKernel2 k x)
    (dpicResidueShiftIndex2 k x) (originalDPicExtKernelShiftIso2 k x)

def originalExtKernelFullTwistedStalkIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (toDerivedBimodule _ _).obj (originalDPicExtKernel1 k x) ≅
      (toDerivedBimodule _ _).obj (MaoLuBimoduleNormalForms.twistedStalk
        (dpicResidueShiftIndex1 k x) (originalExtKernelEndomorphism1 k x)) :=
  regularShiftFullTwistedStalkIso (originalDPicExtKernel1 k x)
    (dpicResidueShiftIndex1 k x) (originalDPicExtKernelShiftIso1 k x)

def originalExtKernelFullTwistedStalkIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (toDerivedBimodule _ _).obj (originalDPicExtKernel2 k x) ≅
      (toDerivedBimodule _ _).obj (MaoLuBimoduleNormalForms.twistedStalk
        (dpicResidueShiftIndex2 k x) (originalExtKernelEndomorphism2 k x)) :=
  regularShiftFullTwistedStalkIso (originalDPicExtKernel2 k x)
    (dpicResidueShiftIndex2 k x) (originalDPicExtKernelShiftIso2 k x)

def originalExtKernelFullGraphIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (toDerivedBimodule _ _).obj (originalDPicExtKernel1 k x) ≅
      (toDerivedBimodule _ _).obj (MaoLuCentralBimod.centralShift (-dpicResidueShiftIndex1 k x)) ⊗
        (toDerivedBimodule _ _).obj (MaoLuQuasiIsoPicard.graph
          (constantAlgebraMap (originalExtKernelEndomorphism1 k x))) :=
  regularShiftFullEndomorphismGraphIso (originalDPicExtKernel1 k x)
    (dpicResidueShiftIndex1 k x) (originalDPicExtKernelShiftIso1 k x)

def originalExtKernelFullGraphIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (toDerivedBimodule _ _).obj (originalDPicExtKernel2 k x) ≅
      (toDerivedBimodule _ _).obj (MaoLuCentralBimod.centralShift (-dpicResidueShiftIndex2 k x)) ⊗
        (toDerivedBimodule _ _).obj (MaoLuQuasiIsoPicard.graph
          (constantAlgebraMap (originalExtKernelEndomorphism2 k x))) :=
  regularShiftFullEndomorphismGraphIso (originalDPicExtKernel2 k x)
    (dpicResidueShiftIndex2 k x) (originalDPicExtKernelShiftIso2 k x)

def originalFullDerivedTensorHomRecoveryIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (MaoLuDerivedPairs.derivedTensor (dgAlgebra (data1 k))
        (constantAlgebra (R := k) (Truncated k 3)) (constantAlgebra (R := k) (Truncated k 3))).obj
      ((toDerivedBimodule _ _).obj (koszulBimodule1 k),
        (toDerivedBimodule _ _).obj (originalDPicExtKernel1 k x)) ≅
      (toDerivedBimodule _ _).obj (originalDPicHomKernel1 k x) :=
  fullDerivedTensorHomEvaluationIso _ (MaoLuKoszulGenerators.koszulLeft_isKProjective1 k)
    (MaoLuKoszulGenerators.koszulRightActionUnit1_quasiIso k) _
    ((koszulCovariantSourceCells_iff1 k _).2 (originalDPicHomKernel_finite1 k x))

def originalFullDerivedTensorHomRecoveryIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (MaoLuDerivedPairs.derivedTensor (dgAlgebra (data2 k))
        (constantAlgebra (R := k) (Truncated k 4)) (constantAlgebra (R := k) (Truncated k 4))).obj
      ((toDerivedBimodule _ _).obj (koszulBimodule2 k),
        (toDerivedBimodule _ _).obj (originalDPicExtKernel2 k x)) ≅
      (toDerivedBimodule _ _).obj (originalDPicHomKernel2 k x) :=
  fullDerivedTensorHomEvaluationIso _ (MaoLuKoszulGenerators.koszulLeft_isKProjective2 k)
    (MaoLuKoszulGenerators.koszulRightActionUnit2_quasiIso k) _
    ((koszulCovariantSourceCells_iff2 k _).2 (originalDPicHomKernel_finite2 k x))

end
end MaoLuExtKernelGraphs
