import MaoLuExtKernelGraphs.PaperPicardKernels
namespace MaoLuExtKernelGraphs.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulBimodules
noncomputable section
def rational_rightAutomorphism1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalExtKernelAutomorphism1 ℚ x

def rational_rightAutomorphismSpec1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalExtKernelAutomorphism1_toAlgHom ℚ x

def rational_fullAutomorphismIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalExtKernelFullAutomorphismIso1 ℚ x

def rational_actualExtDPic1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalExtKernelDPic1 ℚ x

def rational_actualExtDPicClass1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalExtKernelDPic1_class ℚ x

def rational_twoSidedTilting1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalExtKernel1_twoSidedTilting ℚ x

def rational_fullGraphIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalExtKernelFullGraphIso1 ℚ x

def rational_fullDerivedTensorRecovery1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalFullDerivedTensorHomRecoveryIso1 ℚ x

def rational_HomKernelEndAlgebra1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalHomKernelRightScalarEndEquiv1 ℚ x

def rational_ExtKernelEndAlgebra1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalExtKernelRightScalarEndEquiv1 ℚ x

def rational_HomKernelRightAction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (s : (Truncated ℚ 3))  :=
  originalHomKernelRightScalarEndEquiv1_apply ℚ x s

def rational_ExtKernelRightAction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (s : (Truncated ℚ 3))  :=
  originalExtKernelRightScalarEndEquiv1_apply ℚ x s

def rational_DGRightAction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (s : (Truncated ℚ 3))  :=
  dgFunctor_rightScalar (bimoduleHomDGFunctor (MaoLuBimoduleBidual.dpicResolvingRepresentative (dgAlgebra (data1 ℚ)) x)) (koszulBimodule1 ℚ) s

def rational_originalRightEndAlgebra1 (s : (Truncated ℚ 3))  :=
  koszulRightScalarDerivedEquiv1_apply ℚ s

def rational_rightAutomorphism2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalExtKernelAutomorphism2 ℚ x

def rational_rightAutomorphismSpec2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalExtKernelAutomorphism2_toAlgHom ℚ x

def rational_fullAutomorphismIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalExtKernelFullAutomorphismIso2 ℚ x

def rational_actualExtDPic2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalExtKernelDPic2 ℚ x

def rational_actualExtDPicClass2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalExtKernelDPic2_class ℚ x

def rational_twoSidedTilting2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalExtKernel2_twoSidedTilting ℚ x

def rational_fullGraphIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalExtKernelFullGraphIso2 ℚ x

def rational_fullDerivedTensorRecovery2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalFullDerivedTensorHomRecoveryIso2 ℚ x

def rational_HomKernelEndAlgebra2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalHomKernelRightScalarEndEquiv2 ℚ x

def rational_ExtKernelEndAlgebra2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalExtKernelRightScalarEndEquiv2 ℚ x

def rational_HomKernelRightAction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (s : (Truncated ℚ 4))  :=
  originalHomKernelRightScalarEndEquiv2_apply ℚ x s

def rational_ExtKernelRightAction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (s : (Truncated ℚ 4))  :=
  originalExtKernelRightScalarEndEquiv2_apply ℚ x s

def rational_DGRightAction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (s : (Truncated ℚ 4))  :=
  dgFunctor_rightScalar (bimoduleHomDGFunctor (MaoLuBimoduleBidual.dpicResolvingRepresentative (dgAlgebra (data2 ℚ)) x)) (koszulBimodule2 ℚ) s

def rational_originalRightEndAlgebra2 (s : (Truncated ℚ 4))  :=
  koszulRightScalarDerivedEquiv2_apply ℚ s

def paper_rightAutomorphism1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalExtKernelAutomorphism1 K x

def paper_rightAutomorphismSpec1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalExtKernelAutomorphism1_toAlgHom K x

def paper_fullAutomorphismIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalExtKernelFullAutomorphismIso1 K x

def paper_actualExtDPic1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalExtKernelDPic1 K x

def paper_actualExtDPicClass1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalExtKernelDPic1_class K x

def paper_twoSidedTilting1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalExtKernel1_twoSidedTilting K x

def paper_fullGraphIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalExtKernelFullGraphIso1 K x

def paper_fullDerivedTensorRecovery1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalFullDerivedTensorHomRecoveryIso1 K x

def paper_HomKernelEndAlgebra1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalHomKernelRightScalarEndEquiv1 K x

def paper_ExtKernelEndAlgebra1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalExtKernelRightScalarEndEquiv1 K x

def paper_HomKernelRightAction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (s : (Truncated K 3))  :=
  originalHomKernelRightScalarEndEquiv1_apply K x s

def paper_ExtKernelRightAction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (s : (Truncated K 3))  :=
  originalExtKernelRightScalarEndEquiv1_apply K x s

def paper_DGRightAction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (s : (Truncated K 3))  :=
  dgFunctor_rightScalar (bimoduleHomDGFunctor (MaoLuBimoduleBidual.dpicResolvingRepresentative (dgAlgebra (data1 K)) x)) (koszulBimodule1 K) s

def paper_originalRightEndAlgebra1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : (Truncated K 3))  :=
  koszulRightScalarDerivedEquiv1_apply K s

def paper_rightAutomorphism2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalExtKernelAutomorphism2 K x

def paper_rightAutomorphismSpec2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalExtKernelAutomorphism2_toAlgHom K x

def paper_fullAutomorphismIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalExtKernelFullAutomorphismIso2 K x

def paper_actualExtDPic2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalExtKernelDPic2 K x

def paper_actualExtDPicClass2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalExtKernelDPic2_class K x

def paper_twoSidedTilting2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalExtKernel2_twoSidedTilting K x

def paper_fullGraphIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalExtKernelFullGraphIso2 K x

def paper_fullDerivedTensorRecovery2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalFullDerivedTensorHomRecoveryIso2 K x

def paper_HomKernelEndAlgebra2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalHomKernelRightScalarEndEquiv2 K x

def paper_ExtKernelEndAlgebra2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalExtKernelRightScalarEndEquiv2 K x

def paper_HomKernelRightAction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (s : (Truncated K 4))  :=
  originalHomKernelRightScalarEndEquiv2_apply K x s

def paper_ExtKernelRightAction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (s : (Truncated K 4))  :=
  originalExtKernelRightScalarEndEquiv2_apply K x s

def paper_DGRightAction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (s : (Truncated K 4))  :=
  dgFunctor_rightScalar (bimoduleHomDGFunctor (MaoLuBimoduleBidual.dpicResolvingRepresentative (dgAlgebra (data2 K)) x)) (koszulBimodule2 K) s

def paper_originalRightEndAlgebra2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (s : (Truncated K 4))  :=
  koszulRightScalarDerivedEquiv2_apply K s

def characteristic2_rightAutomorphism1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalExtKernelAutomorphism1 (ZMod 2) x

def characteristic2_rightAutomorphismSpec1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalExtKernelAutomorphism1_toAlgHom (ZMod 2) x

def characteristic2_fullAutomorphismIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalExtKernelFullAutomorphismIso1 (ZMod 2) x

def characteristic2_actualExtDPic1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalExtKernelDPic1 (ZMod 2) x

def characteristic2_actualExtDPicClass1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalExtKernelDPic1_class (ZMod 2) x

def characteristic2_twoSidedTilting1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalExtKernel1_twoSidedTilting (ZMod 2) x

def characteristic2_fullGraphIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalExtKernelFullGraphIso1 (ZMod 2) x

def characteristic2_fullDerivedTensorRecovery1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalFullDerivedTensorHomRecoveryIso1 (ZMod 2) x

def characteristic2_HomKernelEndAlgebra1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalHomKernelRightScalarEndEquiv1 (ZMod 2) x

def characteristic2_ExtKernelEndAlgebra1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalExtKernelRightScalarEndEquiv1 (ZMod 2) x

def characteristic2_HomKernelRightAction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (s : (Truncated (ZMod 2) 3))  :=
  originalHomKernelRightScalarEndEquiv1_apply (ZMod 2) x s

def characteristic2_ExtKernelRightAction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (s : (Truncated (ZMod 2) 3))  :=
  originalExtKernelRightScalarEndEquiv1_apply (ZMod 2) x s

def characteristic2_DGRightAction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (s : (Truncated (ZMod 2) 3))  :=
  dgFunctor_rightScalar (bimoduleHomDGFunctor (MaoLuBimoduleBidual.dpicResolvingRepresentative (dgAlgebra (data1 (ZMod 2))) x)) (koszulBimodule1 (ZMod 2)) s

def characteristic2_originalRightEndAlgebra1 (s : (Truncated (ZMod 2) 3))  :=
  koszulRightScalarDerivedEquiv1_apply (ZMod 2) s

def characteristic2_rightAutomorphism2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalExtKernelAutomorphism2 (ZMod 2) x

def characteristic2_rightAutomorphismSpec2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalExtKernelAutomorphism2_toAlgHom (ZMod 2) x

def characteristic2_fullAutomorphismIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalExtKernelFullAutomorphismIso2 (ZMod 2) x

def characteristic2_actualExtDPic2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalExtKernelDPic2 (ZMod 2) x

def characteristic2_actualExtDPicClass2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalExtKernelDPic2_class (ZMod 2) x

def characteristic2_twoSidedTilting2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalExtKernel2_twoSidedTilting (ZMod 2) x

def characteristic2_fullGraphIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalExtKernelFullGraphIso2 (ZMod 2) x

def characteristic2_fullDerivedTensorRecovery2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalFullDerivedTensorHomRecoveryIso2 (ZMod 2) x

def characteristic2_HomKernelEndAlgebra2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalHomKernelRightScalarEndEquiv2 (ZMod 2) x

def characteristic2_ExtKernelEndAlgebra2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalExtKernelRightScalarEndEquiv2 (ZMod 2) x

def characteristic2_HomKernelRightAction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (s : (Truncated (ZMod 2) 4))  :=
  originalHomKernelRightScalarEndEquiv2_apply (ZMod 2) x s

def characteristic2_ExtKernelRightAction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (s : (Truncated (ZMod 2) 4))  :=
  originalExtKernelRightScalarEndEquiv2_apply (ZMod 2) x s

def characteristic2_DGRightAction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (s : (Truncated (ZMod 2) 4))  :=
  dgFunctor_rightScalar (bimoduleHomDGFunctor (MaoLuBimoduleBidual.dpicResolvingRepresentative (dgAlgebra (data2 (ZMod 2))) x)) (koszulBimodule2 (ZMod 2)) s

def characteristic2_originalRightEndAlgebra2 (s : (Truncated (ZMod 2) 4))  :=
  koszulRightScalarDerivedEquiv2_apply (ZMod 2) s

end
end MaoLuExtKernelGraphs.Examples
