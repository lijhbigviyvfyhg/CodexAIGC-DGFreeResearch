import MaoLuKoszulEvaluation.FullEvaluation
namespace MaoLuKoszulEvaluation.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
open MaoLuKoszulGenerators MaoLuFiniteCohomology
noncomputable section
def rational_tensorAction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicResolvingTensorIso (dgAlgebra (data1 ℚ)) x

def rational_homInverse1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicResolvingHomInverseIso (dgAlgebra (data1 ℚ)) x

def rational_strictHomInverse1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  dpicResolvingStrictHomInverseIso (dgAlgebra (data1 ℚ)) x

def rational_homKernelShift1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicHomKernelShiftIso1 ℚ x

def rational_ExtKernelShift1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicExtKernelShiftIso1 ℚ x

def rational_fullEvaluation1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  fullHomEvaluation (koszulBimodule1 ℚ) (originalDPicHomKernel1 ℚ x)

def rational_resolvedEvaluation1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  resolvedFullHomEvaluation (koszulBimodule1 ℚ) (originalDPicHomKernel1 ℚ x)

def rational_resolvedEvaluationLeft1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  resolvedFullHomEvaluation_left (koszulBimodule1 ℚ) (originalDPicHomKernel1 ℚ x)

def rational_strictUnit1  :=
  strictRegularHomUnit_quasiIso (koszulBimodule1 ℚ) (koszulRightActionUnit1_quasiIso ℚ)

def rational_derivedUnit1  :=
  moduleRegularUnit_isIso (koszulBimodule1 ℚ) (koszulLeft_isKProjective1 ℚ) (koszulRightActionUnit1_quasiIso ℚ)

def rational_unitCompact1 (X : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulTensorHomUnit_compact1 ℚ X hX

def rational_counitFinite1 (X : Derived (dgAlgebra (data1 ℚ))) (hX : finiteCohomology (dgAlgebra (data1 ℚ)) X)  :=
  koszulTensorHomCounit_finite1 ℚ X hX

def rational_covariantMorita1  :=
  koszulCovariantMoritaEquivalence1 ℚ

def rational_forwardComparison1  :=
  koszulCovariantMoritaForwardComparison1 ℚ

def rational_inverseComparison1  :=
  koszulCovariantMoritaInverseComparison1 ℚ

def rational_HomResidue1  :=
  koszulCovariantHomResidueIso1 ℚ

def rational_fullHomComputes1  :=
  fullHomFunctorFactors (koszulBimodule1 ℚ) (dgAlgebra (data1 ℚ)) (koszulLeft_isKProjective1 ℚ)

def rational_tensorAction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicResolvingTensorIso (dgAlgebra (data2 ℚ)) x

def rational_homInverse2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicResolvingHomInverseIso (dgAlgebra (data2 ℚ)) x

def rational_strictHomInverse2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  dpicResolvingStrictHomInverseIso (dgAlgebra (data2 ℚ)) x

def rational_homKernelShift2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicHomKernelShiftIso2 ℚ x

def rational_ExtKernelShift2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicExtKernelShiftIso2 ℚ x

def rational_fullEvaluation2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  fullHomEvaluation (koszulBimodule2 ℚ) (originalDPicHomKernel2 ℚ x)

def rational_resolvedEvaluation2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  resolvedFullHomEvaluation (koszulBimodule2 ℚ) (originalDPicHomKernel2 ℚ x)

def rational_resolvedEvaluationLeft2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  resolvedFullHomEvaluation_left (koszulBimodule2 ℚ) (originalDPicHomKernel2 ℚ x)

def rational_strictUnit2  :=
  strictRegularHomUnit_quasiIso (koszulBimodule2 ℚ) (koszulRightActionUnit2_quasiIso ℚ)

def rational_derivedUnit2  :=
  moduleRegularUnit_isIso (koszulBimodule2 ℚ) (koszulLeft_isKProjective2 ℚ) (koszulRightActionUnit2_quasiIso ℚ)

def rational_unitCompact2 (X : Derived (constantAlgebra (R := ℚ) (Truncated ℚ 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulTensorHomUnit_compact2 ℚ X hX

def rational_counitFinite2 (X : Derived (dgAlgebra (data2 ℚ))) (hX : finiteCohomology (dgAlgebra (data2 ℚ)) X)  :=
  koszulTensorHomCounit_finite2 ℚ X hX

def rational_covariantMorita2  :=
  koszulCovariantMoritaEquivalence2 ℚ

def rational_forwardComparison2  :=
  koszulCovariantMoritaForwardComparison2 ℚ

def rational_inverseComparison2  :=
  koszulCovariantMoritaInverseComparison2 ℚ

def rational_HomResidue2  :=
  koszulCovariantHomResidueIso2 ℚ

def rational_fullHomComputes2  :=
  fullHomFunctorFactors (koszulBimodule2 ℚ) (dgAlgebra (data2 ℚ)) (koszulLeft_isKProjective2 ℚ)

def paper_tensorAction1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicResolvingTensorIso (dgAlgebra (data1 K)) x

def paper_homInverse1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicResolvingHomInverseIso (dgAlgebra (data1 K)) x

def paper_strictHomInverse1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  dpicResolvingStrictHomInverseIso (dgAlgebra (data1 K)) x

def paper_homKernelShift1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicHomKernelShiftIso1 K x

def paper_ExtKernelShift1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicExtKernelShiftIso1 K x

def paper_fullEvaluation1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  fullHomEvaluation (koszulBimodule1 K) (originalDPicHomKernel1 K x)

def paper_resolvedEvaluation1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  resolvedFullHomEvaluation (koszulBimodule1 K) (originalDPicHomKernel1 K x)

def paper_resolvedEvaluationLeft1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  resolvedFullHomEvaluation_left (koszulBimodule1 K) (originalDPicHomKernel1 K x)

def paper_strictUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  strictRegularHomUnit_quasiIso (koszulBimodule1 K) (koszulRightActionUnit1_quasiIso K)

def paper_derivedUnit1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  moduleRegularUnit_isIso (koszulBimodule1 K) (koszulLeft_isKProjective1 K) (koszulRightActionUnit1_quasiIso K)

def paper_unitCompact1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (constantAlgebra (R := K) (Truncated K 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulTensorHomUnit_compact1 K X hX

def paper_counitFinite1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data1 K))) (hX : finiteCohomology (dgAlgebra (data1 K)) X)  :=
  koszulTensorHomCounit_finite1 K X hX

def paper_covariantMorita1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCovariantMoritaEquivalence1 K

def paper_forwardComparison1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCovariantMoritaForwardComparison1 K

def paper_inverseComparison1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCovariantMoritaInverseComparison1 K

def paper_HomResidue1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCovariantHomResidueIso1 K

def paper_fullHomComputes1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  fullHomFunctorFactors (koszulBimodule1 K) (dgAlgebra (data1 K)) (koszulLeft_isKProjective1 K)

def paper_tensorAction2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicResolvingTensorIso (dgAlgebra (data2 K)) x

def paper_homInverse2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicResolvingHomInverseIso (dgAlgebra (data2 K)) x

def paper_strictHomInverse2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  dpicResolvingStrictHomInverseIso (dgAlgebra (data2 K)) x

def paper_homKernelShift2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicHomKernelShiftIso2 K x

def paper_ExtKernelShift2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicExtKernelShiftIso2 K x

def paper_fullEvaluation2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  fullHomEvaluation (koszulBimodule2 K) (originalDPicHomKernel2 K x)

def paper_resolvedEvaluation2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  resolvedFullHomEvaluation (koszulBimodule2 K) (originalDPicHomKernel2 K x)

def paper_resolvedEvaluationLeft2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  resolvedFullHomEvaluation_left (koszulBimodule2 K) (originalDPicHomKernel2 K x)

def paper_strictUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  strictRegularHomUnit_quasiIso (koszulBimodule2 K) (koszulRightActionUnit2_quasiIso K)

def paper_derivedUnit2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  moduleRegularUnit_isIso (koszulBimodule2 K) (koszulLeft_isKProjective2 K) (koszulRightActionUnit2_quasiIso K)

def paper_unitCompact2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (constantAlgebra (R := K) (Truncated K 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulTensorHomUnit_compact2 K X hX

def paper_counitFinite2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (X : Derived (dgAlgebra (data2 K))) (hX : finiteCohomology (dgAlgebra (data2 K)) X)  :=
  koszulTensorHomCounit_finite2 K X hX

def paper_covariantMorita2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCovariantMoritaEquivalence2 K

def paper_forwardComparison2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCovariantMoritaForwardComparison2 K

def paper_inverseComparison2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCovariantMoritaInverseComparison2 K

def paper_HomResidue2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  koszulCovariantHomResidueIso2 K

def paper_fullHomComputes2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  fullHomFunctorFactors (koszulBimodule2 K) (dgAlgebra (data2 K)) (koszulLeft_isKProjective2 K)

def characteristic2_tensorAction1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicResolvingTensorIso (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_homInverse1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicResolvingHomInverseIso (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_strictHomInverse1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  dpicResolvingStrictHomInverseIso (dgAlgebra (data1 (ZMod 2))) x

def characteristic2_homKernelShift1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicHomKernelShiftIso1 (ZMod 2) x

def characteristic2_ExtKernelShift1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicExtKernelShiftIso1 (ZMod 2) x

def characteristic2_fullEvaluation1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  fullHomEvaluation (koszulBimodule1 (ZMod 2)) (originalDPicHomKernel1 (ZMod 2) x)

def characteristic2_resolvedEvaluation1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  resolvedFullHomEvaluation (koszulBimodule1 (ZMod 2)) (originalDPicHomKernel1 (ZMod 2) x)

def characteristic2_resolvedEvaluationLeft1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  resolvedFullHomEvaluation_left (koszulBimodule1 (ZMod 2)) (originalDPicHomKernel1 (ZMod 2) x)

def characteristic2_strictUnit1  :=
  strictRegularHomUnit_quasiIso (koszulBimodule1 (ZMod 2)) (koszulRightActionUnit1_quasiIso (ZMod 2))

def characteristic2_derivedUnit1  :=
  moduleRegularUnit_isIso (koszulBimodule1 (ZMod 2)) (koszulLeft_isKProjective1 (ZMod 2)) (koszulRightActionUnit1_quasiIso (ZMod 2))

def characteristic2_unitCompact1 (X : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulTensorHomUnit_compact1 (ZMod 2) X hX

def characteristic2_counitFinite1 (X : Derived (dgAlgebra (data1 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data1 (ZMod 2))) X)  :=
  koszulTensorHomCounit_finite1 (ZMod 2) X hX

def characteristic2_covariantMorita1  :=
  koszulCovariantMoritaEquivalence1 (ZMod 2)

def characteristic2_forwardComparison1  :=
  koszulCovariantMoritaForwardComparison1 (ZMod 2)

def characteristic2_inverseComparison1  :=
  koszulCovariantMoritaInverseComparison1 (ZMod 2)

def characteristic2_HomResidue1  :=
  koszulCovariantHomResidueIso1 (ZMod 2)

def characteristic2_fullHomComputes1  :=
  fullHomFunctorFactors (koszulBimodule1 (ZMod 2)) (dgAlgebra (data1 (ZMod 2))) (koszulLeft_isKProjective1 (ZMod 2))

def characteristic2_tensorAction2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicResolvingTensorIso (dgAlgebra (data2 (ZMod 2))) x

def characteristic2_homInverse2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicResolvingHomInverseIso (dgAlgebra (data2 (ZMod 2))) x

def characteristic2_strictHomInverse2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  dpicResolvingStrictHomInverseIso (dgAlgebra (data2 (ZMod 2))) x

def characteristic2_homKernelShift2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicHomKernelShiftIso2 (ZMod 2) x

def characteristic2_ExtKernelShift2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicExtKernelShiftIso2 (ZMod 2) x

def characteristic2_fullEvaluation2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  fullHomEvaluation (koszulBimodule2 (ZMod 2)) (originalDPicHomKernel2 (ZMod 2) x)

def characteristic2_resolvedEvaluation2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  resolvedFullHomEvaluation (koszulBimodule2 (ZMod 2)) (originalDPicHomKernel2 (ZMod 2) x)

def characteristic2_resolvedEvaluationLeft2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  resolvedFullHomEvaluation_left (koszulBimodule2 (ZMod 2)) (originalDPicHomKernel2 (ZMod 2) x)

def characteristic2_strictUnit2  :=
  strictRegularHomUnit_quasiIso (koszulBimodule2 (ZMod 2)) (koszulRightActionUnit2_quasiIso (ZMod 2))

def characteristic2_derivedUnit2  :=
  moduleRegularUnit_isIso (koszulBimodule2 (ZMod 2)) (koszulLeft_isKProjective2 (ZMod 2)) (koszulRightActionUnit2_quasiIso (ZMod 2))

def characteristic2_unitCompact2 (X : Derived (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))) (hX : MaoLuCompact.IsCompact.{1,1,0} X)  :=
  koszulTensorHomUnit_compact2 (ZMod 2) X hX

def characteristic2_counitFinite2 (X : Derived (dgAlgebra (data2 (ZMod 2)))) (hX : finiteCohomology (dgAlgebra (data2 (ZMod 2))) X)  :=
  koszulTensorHomCounit_finite2 (ZMod 2) X hX

def characteristic2_covariantMorita2  :=
  koszulCovariantMoritaEquivalence2 (ZMod 2)

def characteristic2_forwardComparison2  :=
  koszulCovariantMoritaForwardComparison2 (ZMod 2)

def characteristic2_inverseComparison2  :=
  koszulCovariantMoritaInverseComparison2 (ZMod 2)

def characteristic2_HomResidue2  :=
  koszulCovariantHomResidueIso2 (ZMod 2)

def characteristic2_fullHomComputes2  :=
  fullHomFunctorFactors (koszulBimodule2 (ZMod 2)) (dgAlgebra (data2 (ZMod 2))) (koszulLeft_isKProjective2 (ZMod 2))

end
end MaoLuKoszulEvaluation.Examples
