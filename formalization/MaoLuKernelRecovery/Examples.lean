import MaoLuKernelRecovery.PaperRecovery
namespace MaoLuKernelRecovery.Examples
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuBimod MaoLuKoszulBimodules MaoLuKoszulDual
open MaoLuKoszulEvaluation MaoLuBimoduleBidual MaoLuExtKernelGraphs MaoLuKoszulBidual
noncomputable section
def rational_reverseFunctor1  :=
  originalReverseHomFunctor1 ℚ

def rational_oppositeBidual1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  originalDPicOppositeBidualIso1 ℚ x

def rational_fullHomRecovery1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (e : (toDerivedBimodule (dgAlgebra (data1 ℚ)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (originalDPicHomKernel1 ℚ x) ≅ (toDerivedBimodule (dgAlgebra (data1 ℚ)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (originalDPicHomKernel1 ℚ y))  :=
  originalDPicHomKernelRecoveryIso1 ℚ x y e

def rational_fullExtRecovery1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (e : (toDerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (originalDPicExtKernel1 ℚ x) ≅ (toDerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 3)) (constantAlgebra (R := ℚ) (Truncated ℚ 3))).obj (originalDPicExtKernel1 ℚ y))  :=
  originalDPicExtKernelRecoveryIso1 ℚ x y e

def rational_kernelInjectivity1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ))) (h : originalExtKernelDPic1 ℚ x = originalExtKernelDPic1 ℚ y)  :=
  originalExtKernelDPic1_injective ℚ h

def rational_oppositeEquivalence1  :=
  oppositeDerivedEquivalence (dgAlgebra (data1 ℚ)) (dgAlgebra (data1 ℚ))

def rational_firstHomActions1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  firstHomOppositeLeftIso (dpicResolvingRepresentative (dgAlgebra (data1 ℚ)) x) (koszulBimodule1 ℚ)

def rational_canonicalSignedComparison1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  fullOppositeBidualEvaluation_comparison (koszulBimodule1 ℚ) (dpicResolvingRepresentative (dgAlgebra (data1 ℚ)) x)

def rational_fullBidualQuasiIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 ℚ)))  :=
  fullOppositeBidualEvaluation_quasiIso (koszulBimodule1 ℚ) (canonicalBidualRegular1_quasiIso ℚ) (dpicResolvingRepresentative (dgAlgebra (data1 ℚ)) x) (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

def rational_reverseFunctor2  :=
  originalReverseHomFunctor2 ℚ

def rational_oppositeBidual2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  originalDPicOppositeBidualIso2 ℚ x

def rational_fullHomRecovery2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (e : (toDerivedBimodule (dgAlgebra (data2 ℚ)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (originalDPicHomKernel2 ℚ x) ≅ (toDerivedBimodule (dgAlgebra (data2 ℚ)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (originalDPicHomKernel2 ℚ y))  :=
  originalDPicHomKernelRecoveryIso2 ℚ x y e

def rational_fullExtRecovery2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (e : (toDerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (originalDPicExtKernel2 ℚ x) ≅ (toDerivedBimodule (constantAlgebra (R := ℚ) (Truncated ℚ 4)) (constantAlgebra (R := ℚ) (Truncated ℚ 4))).obj (originalDPicExtKernel2 ℚ y))  :=
  originalDPicExtKernelRecoveryIso2 ℚ x y e

def rational_kernelInjectivity2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ))) (h : originalExtKernelDPic2 ℚ x = originalExtKernelDPic2 ℚ y)  :=
  originalExtKernelDPic2_injective ℚ h

def rational_oppositeEquivalence2  :=
  oppositeDerivedEquivalence (dgAlgebra (data2 ℚ)) (dgAlgebra (data2 ℚ))

def rational_firstHomActions2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  firstHomOppositeLeftIso (dpicResolvingRepresentative (dgAlgebra (data2 ℚ)) x) (koszulBimodule2 ℚ)

def rational_canonicalSignedComparison2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  fullOppositeBidualEvaluation_comparison (koszulBimodule2 ℚ) (dpicResolvingRepresentative (dgAlgebra (data2 ℚ)) x)

def rational_fullBidualQuasiIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 ℚ)))  :=
  fullOppositeBidualEvaluation_quasiIso (koszulBimodule2 ℚ) (canonicalBidualRegular2_quasiIso ℚ) (dpicResolvingRepresentative (dgAlgebra (data2 ℚ)) x) (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

def paper_reverseFunctor1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalReverseHomFunctor1 K

def paper_oppositeBidual1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  originalDPicOppositeBidualIso1 K x

def paper_fullHomRecovery1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (e : (toDerivedBimodule (dgAlgebra (data1 K)) (constantAlgebra (R := K) (Truncated K 3))).obj (originalDPicHomKernel1 K x) ≅ (toDerivedBimodule (dgAlgebra (data1 K)) (constantAlgebra (R := K) (Truncated K 3))).obj (originalDPicHomKernel1 K y))  :=
  originalDPicHomKernelRecoveryIso1 K x y e

def paper_fullExtRecovery1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (e : (toDerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))).obj (originalDPicExtKernel1 K x) ≅ (toDerivedBimodule (constantAlgebra (R := K) (Truncated K 3)) (constantAlgebra (R := K) (Truncated K 3))).obj (originalDPicExtKernel1 K y))  :=
  originalDPicExtKernelRecoveryIso1 K x y e

def paper_kernelInjectivity1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K))) (h : originalExtKernelDPic1 K x = originalExtKernelDPic1 K y)  :=
  originalExtKernelDPic1_injective K h

def paper_oppositeEquivalence1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  oppositeDerivedEquivalence (dgAlgebra (data1 K)) (dgAlgebra (data1 K))

def paper_firstHomActions1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  firstHomOppositeLeftIso (dpicResolvingRepresentative (dgAlgebra (data1 K)) x) (koszulBimodule1 K)

def paper_canonicalSignedComparison1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  fullOppositeBidualEvaluation_comparison (koszulBimodule1 K) (dpicResolvingRepresentative (dgAlgebra (data1 K)) x)

def paper_fullBidualQuasiIso1 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 K)))  :=
  fullOppositeBidualEvaluation_quasiIso (koszulBimodule1 K) (canonicalBidualRegular1_quasiIso K) (dpicResolvingRepresentative (dgAlgebra (data1 K)) x) (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

def paper_reverseFunctor2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  originalReverseHomFunctor2 K

def paper_oppositeBidual2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  originalDPicOppositeBidualIso2 K x

def paper_fullHomRecovery2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (e : (toDerivedBimodule (dgAlgebra (data2 K)) (constantAlgebra (R := K) (Truncated K 4))).obj (originalDPicHomKernel2 K x) ≅ (toDerivedBimodule (dgAlgebra (data2 K)) (constantAlgebra (R := K) (Truncated K 4))).obj (originalDPicHomKernel2 K y))  :=
  originalDPicHomKernelRecoveryIso2 K x y e

def paper_fullExtRecovery2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (e : (toDerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))).obj (originalDPicExtKernel2 K x) ≅ (toDerivedBimodule (constantAlgebra (R := K) (Truncated K 4)) (constantAlgebra (R := K) (Truncated K 4))).obj (originalDPicExtKernel2 K y))  :=
  originalDPicExtKernelRecoveryIso2 K x y e

def paper_kernelInjectivity2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K))) (h : originalExtKernelDPic2 K x = originalExtKernelDPic2 K y)  :=
  originalExtKernelDPic2_injective K h

def paper_oppositeEquivalence2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K]  :=
  oppositeDerivedEquivalence (dgAlgebra (data2 K)) (dgAlgebra (data2 K))

def paper_firstHomActions2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  firstHomOppositeLeftIso (dpicResolvingRepresentative (dgAlgebra (data2 K)) x) (koszulBimodule2 K)

def paper_canonicalSignedComparison2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  fullOppositeBidualEvaluation_comparison (koszulBimodule2 K) (dpicResolvingRepresentative (dgAlgebra (data2 K)) x)

def paper_fullBidualQuasiIso2 (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 K)))  :=
  fullOppositeBidualEvaluation_quasiIso (koszulBimodule2 K) (canonicalBidualRegular2_quasiIso K) (dpicResolvingRepresentative (dgAlgebra (data2 K)) x) (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

def characteristic2_reverseFunctor1  :=
  originalReverseHomFunctor1 (ZMod 2)

def characteristic2_oppositeBidual1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  originalDPicOppositeBidualIso1 (ZMod 2) x

def characteristic2_fullHomRecovery1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (e : (toDerivedBimodule (dgAlgebra (data1 (ZMod 2))) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (originalDPicHomKernel1 (ZMod 2) x) ≅ (toDerivedBimodule (dgAlgebra (data1 (ZMod 2))) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (originalDPicHomKernel1 (ZMod 2) y))  :=
  originalDPicHomKernelRecoveryIso1 (ZMod 2) x y e

def characteristic2_fullExtRecovery1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (e : (toDerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (originalDPicExtKernel1 (ZMod 2) x) ≅ (toDerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 3))).obj (originalDPicExtKernel1 (ZMod 2) y))  :=
  originalDPicExtKernelRecoveryIso1 (ZMod 2) x y e

def characteristic2_kernelInjectivity1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2)))) (h : originalExtKernelDPic1 (ZMod 2) x = originalExtKernelDPic1 (ZMod 2) y)  :=
  originalExtKernelDPic1_injective (ZMod 2) h

def characteristic2_oppositeEquivalence1  :=
  oppositeDerivedEquivalence (dgAlgebra (data1 (ZMod 2))) (dgAlgebra (data1 (ZMod 2)))

def characteristic2_firstHomActions1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  firstHomOppositeLeftIso (dpicResolvingRepresentative (dgAlgebra (data1 (ZMod 2))) x) (koszulBimodule1 (ZMod 2))

def characteristic2_canonicalSignedComparison1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  fullOppositeBidualEvaluation_comparison (koszulBimodule1 (ZMod 2)) (dpicResolvingRepresentative (dgAlgebra (data1 (ZMod 2))) x)

def characteristic2_fullBidualQuasiIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 (ZMod 2))))  :=
  fullOppositeBidualEvaluation_quasiIso (koszulBimodule1 (ZMod 2)) (canonicalBidualRegular1_quasiIso (ZMod 2)) (dpicResolvingRepresentative (dgAlgebra (data1 (ZMod 2))) x) (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

def characteristic2_reverseFunctor2  :=
  originalReverseHomFunctor2 (ZMod 2)

def characteristic2_oppositeBidual2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  originalDPicOppositeBidualIso2 (ZMod 2) x

def characteristic2_fullHomRecovery2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (e : (toDerivedBimodule (dgAlgebra (data2 (ZMod 2))) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (originalDPicHomKernel2 (ZMod 2) x) ≅ (toDerivedBimodule (dgAlgebra (data2 (ZMod 2))) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (originalDPicHomKernel2 (ZMod 2) y))  :=
  originalDPicHomKernelRecoveryIso2 (ZMod 2) x y e

def characteristic2_fullExtRecovery2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (e : (toDerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (originalDPicExtKernel2 (ZMod 2) x) ≅ (toDerivedBimodule (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4)) (constantAlgebra (R := (ZMod 2)) (Truncated (ZMod 2) 4))).obj (originalDPicExtKernel2 (ZMod 2) y))  :=
  originalDPicExtKernelRecoveryIso2 (ZMod 2) x y e

def characteristic2_kernelInjectivity2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2)))) (h : originalExtKernelDPic2 (ZMod 2) x = originalExtKernelDPic2 (ZMod 2) y)  :=
  originalExtKernelDPic2_injective (ZMod 2) h

def characteristic2_oppositeEquivalence2  :=
  oppositeDerivedEquivalence (dgAlgebra (data2 (ZMod 2))) (dgAlgebra (data2 (ZMod 2)))

def characteristic2_firstHomActions2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  firstHomOppositeLeftIso (dpicResolvingRepresentative (dgAlgebra (data2 (ZMod 2))) x) (koszulBimodule2 (ZMod 2))

def characteristic2_canonicalSignedComparison2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  fullOppositeBidualEvaluation_comparison (koszulBimodule2 (ZMod 2)) (dpicResolvingRepresentative (dgAlgebra (data2 (ZMod 2))) x)

def characteristic2_fullBidualQuasiIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 (ZMod 2))))  :=
  fullOppositeBidualEvaluation_quasiIso (koszulBimodule2 (ZMod 2)) (canonicalBidualRegular2_quasiIso (ZMod 2)) (dpicResolvingRepresentative (dgAlgebra (data2 (ZMod 2))) x) (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

end
end MaoLuKernelRecovery.Examples
