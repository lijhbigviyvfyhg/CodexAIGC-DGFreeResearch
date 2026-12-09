import MaoLuTensorAction.DPicExact
namespace MaoLuTensorAction.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuDerivedPairs
noncomputable section
def rational_strictTensor (P : Bimod (dgAlgebra (data1 ℚ)) (dgAlgebra (data2 ℚ)))  :=
  moduleTensorFunctor P

def rational_flatInput  :=
  flatModuleInput (dgAlgebra (data1 ℚ))

def rational_kernelFamily  :=
  kernelTensorFamily (dgAlgebra (data1 ℚ)) (dgAlgebra (data2 ℚ))

def rational_kernelModel (P : MaoLuBimod.DerivedBimodule (dgAlgebra (data1 ℚ)) (dgAlgebra (data2 ℚ)))  :=
  kernelTensorModelIso P

def rational_flatComputation (P : Bimod (dgAlgebra (data1 ℚ)) (dgAlgebra (data2 ℚ)))  :=
  moduleTensorFunctorFlatInputIso P

def rational_flatCounit (P : Bimod (dgAlgebra (data1 ℚ)) (dgAlgebra (data2 ℚ)))  :=
  flatTensorCounitIso P

def rational_strictComparison (P : FlatBimodule ((dgAlgebra (data1 ℚ)),(dgAlgebra (data2 ℚ))))  :=
  strictFlatModelTensorComparison P

def rational_modelComparison (M : FlatDerivedBimodule ((dgAlgebra (data1 ℚ)),(dgAlgebra (data2 ℚ))))  :=
  modelTensorKernelComparison M

def rational_dpicModel (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicModuleFunctorIsoModel (dgAlgebra (data1 ℚ)) x

def rational_dpicLinear (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicModuleFunctor_linear (dgAlgebra (data1 ℚ)) x

def rational_dpicShift (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicModuleFunctor_commShift (dgAlgebra (data1 ℚ)) x

def rational_dpicExact (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicModuleFunctor_triangulated (dgAlgebra (data1 ℚ)) x

def rational_dpicInverseShift (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicModuleInverse_commShift (dgAlgebra (data1 ℚ)) x

def rational_dpicEquivalenceExact (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicModuleEquivalence_triangulated (dgAlgebra (data1 ℚ)) x

def rational_dpic2Exact (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicModuleEquivalence_triangulated (dgAlgebra (data2 ℚ)) x

def paper_strictTensor (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (dgAlgebra (data1 K)) (dgAlgebra (data2 K)))  :=
  moduleTensorFunctor P

def paper_flatInput (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  flatModuleInput (dgAlgebra (data1 K))

def paper_kernelFamily (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  kernelTensorFamily (dgAlgebra (data1 K)) (dgAlgebra (data2 K))

def paper_kernelModel (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : MaoLuBimod.DerivedBimodule (dgAlgebra (data1 K)) (dgAlgebra (data2 K)))  :=
  kernelTensorModelIso P

def paper_flatComputation (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (dgAlgebra (data1 K)) (dgAlgebra (data2 K)))  :=
  moduleTensorFunctorFlatInputIso P

def paper_flatCounit (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : Bimod (dgAlgebra (data1 K)) (dgAlgebra (data2 K)))  :=
  flatTensorCounitIso P

def paper_strictComparison (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (P : FlatBimodule ((dgAlgebra (data1 K)),(dgAlgebra (data2 K))))  :=
  strictFlatModelTensorComparison P

def paper_modelComparison (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (M : FlatDerivedBimodule ((dgAlgebra (data1 K)),(dgAlgebra (data2 K))))  :=
  modelTensorKernelComparison M

def paper_dpicModel (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicModuleFunctorIsoModel (dgAlgebra (data1 K)) x

def paper_dpicLinear (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicModuleFunctor_linear (dgAlgebra (data1 K)) x

def paper_dpicShift (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicModuleFunctor_commShift (dgAlgebra (data1 K)) x

def paper_dpicExact (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicModuleFunctor_triangulated (dgAlgebra (data1 K)) x

def paper_dpicInverseShift (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicModuleInverse_commShift (dgAlgebra (data1 K)) x

def paper_dpicEquivalenceExact (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicModuleEquivalence_triangulated (dgAlgebra (data1 K)) x

def paper_dpic2Exact (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicModuleEquivalence_triangulated (dgAlgebra (data2 K)) x

def characteristic2_strictTensor (P : Bimod (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data2 (ZMod 2))))  :=
  moduleTensorFunctor P

def characteristic2_flatInput  :=
  flatModuleInput (dgAlgebra (data1 (ZMod 2)))

def characteristic2_kernelFamily  :=
  kernelTensorFamily (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data2 (ZMod 2)))

def characteristic2_kernelModel (P : MaoLuBimod.DerivedBimodule (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data2 (ZMod 2))))  :=
  kernelTensorModelIso P

def characteristic2_flatComputation (P : Bimod (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data2 (ZMod 2))))  :=
  moduleTensorFunctorFlatInputIso P

def characteristic2_flatCounit (P : Bimod (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data2 (ZMod 2))))  :=
  flatTensorCounitIso P

def characteristic2_strictComparison (P : FlatBimodule ((dgAlgebra (data1 (ZMod 2))),(dgAlgebra (data2 (ZMod 2)))))  :=
  strictFlatModelTensorComparison P

def characteristic2_modelComparison (M : FlatDerivedBimodule ((dgAlgebra (data1 (ZMod 2))),(dgAlgebra (data2 (ZMod 2)))))  :=
  modelTensorKernelComparison M

def characteristic2_dpicModel (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicModuleFunctorIsoModel (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_dpicLinear (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicModuleFunctor_linear (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_dpicShift (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicModuleFunctor_commShift (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_dpicExact (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicModuleFunctor_triangulated (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_dpicInverseShift (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicModuleInverse_commShift (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_dpicEquivalenceExact (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicModuleEquivalence_triangulated (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_dpic2Exact (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicModuleEquivalence_triangulated (dgAlgebra (data2 (ZMod 2))) x

end
end MaoLuTensorAction.Examples
