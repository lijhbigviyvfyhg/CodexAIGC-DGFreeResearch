import MaoLuKernelRecovery.KernelRecovery

namespace MaoLuKernelRecovery
open CategoryTheory MonoidalCategory DGAlgebra MaoLuDG MaoLuExt MaoLuBimod
open MaoLuKoszulBimodules MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulEvaluation MaoLuKoszulDual
open MaoLuBimoduleBidual MaoLuExtKernelGraphs
noncomputable section
variable (k : Type) [Field k]

def originalReverseHomFunctor1 :
    (DerivedBimodule (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3)))ᵒᵖ ⥤ DerivedBimodule (oppositeAlgebra (dgAlgebra (data1 k))) (oppositeAlgebra (dgAlgebra (data1 k))) :=
  reverseHomFunctor (koszulBimodule1 k) (koszulOppositeTarget1_isKInjective k)

def originalDPicOppositeBidualIso1 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k))) :
    (toDerivedBimodule (oppositeAlgebra (dgAlgebra (data1 k))) (oppositeAlgebra (dgAlgebra (data1 k)))).obj
      ((bimoduleOppositeFunctor (dgAlgebra (data1 k)) (dgAlgebra (data1 k))).obj (dpicResolvingRepresentative (dgAlgebra (data1 k)) x)) ≅
    (toDerivedBimodule (oppositeAlgebra (dgAlgebra (data1 k))) (oppositeAlgebra (dgAlgebra (data1 k)))).obj
      ((reverseHomStrict (koszulBimodule1 k)).obj (Opposite.op (originalDPicHomKernel1 k x))) :=
  fullOppositeBidualDerivedIso (koszulBimodule1 k) (canonicalBidualRegular1_quasiIso k) _
    (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

def originalDPicHomKernelRecoveryIso1 (x y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k)))
    (e : (toDerivedBimodule (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3))).obj (originalDPicHomKernel1 k x) ≅
      (toDerivedBimodule (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3))).obj (originalDPicHomKernel1 k y)) :
    (toDerivedBimodule (dgAlgebra (data1 k)) (dgAlgebra (data1 k))).obj (dpicResolvingRepresentative (dgAlgebra (data1 k)) x) ≅
      (toDerivedBimodule (dgAlgebra (data1 k)) (dgAlgebra (data1 k))).obj (dpicResolvingRepresentative (dgAlgebra (data1 k)) y) :=
  fullHomKernelRecoveryIso (koszulBimodule1 k) (canonicalBidualRegular1_quasiIso k)
    (koszulOppositeTarget1_isKInjective k) _ _
    (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_projective _ y)
    (dpicResolvingRepresentative_compact _ x) (dpicResolvingRepresentative_compact _ y) e

def originalDPicExtKernelRecoveryIso1 (x y : MaoLuDerivedTensor.DPic (dgAlgebra (data1 k)))
    (e : (toDerivedBimodule (constantAlgebra (R := k) (Truncated k 3)) (constantAlgebra (R := k) (Truncated k 3))).obj (originalDPicExtKernel1 k x) ≅
      (toDerivedBimodule (constantAlgebra (R := k) (Truncated k 3)) (constantAlgebra (R := k) (Truncated k 3))).obj (originalDPicExtKernel1 k y)) :
    (toDerivedBimodule (dgAlgebra (data1 k)) (dgAlgebra (data1 k))).obj (dpicResolvingRepresentative (dgAlgebra (data1 k)) x) ≅
      (toDerivedBimodule (dgAlgebra (data1 k)) (dgAlgebra (data1 k))).obj (dpicResolvingRepresentative (dgAlgebra (data1 k)) y) :=
  originalDPicHomKernelRecoveryIso1 k x y
    ((originalFullDerivedTensorHomRecoveryIso1 k x).symm ≪≫
      (MaoLuDerivedPairs.derivedTensor (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3)) (constantAlgebra (R := k) (Truncated k 3))).mapIso
        ((Iso.refl ((toDerivedBimodule (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3))).obj (koszulBimodule1 k))).prod e) ≪≫
      originalFullDerivedTensorHomRecoveryIso1 k y)

theorem originalExtKernelDPic1_injective : Function.Injective (originalExtKernelDPic1 k) := by
  intro x y h
  have hc : toSkeleton ((toDerivedBimodule (constantAlgebra (R := k) (Truncated k 3)) (constantAlgebra (R := k) (Truncated k 3))).obj (originalDPicExtKernel1 k x)) =
      toSkeleton ((toDerivedBimodule (constantAlgebra (R := k) (Truncated k 3)) (constantAlgebra (R := k) (Truncated k 3))).obj (originalDPicExtKernel1 k y)) :=
    (originalExtKernelDPic1_class k x).symm.trans
      ((congrArg Units.val h).trans (originalExtKernelDPic1_class k y))
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hc
  apply Units.ext
  exact (dpicResolvingRepresentative_class (dgAlgebra (data1 k)) x).symm.trans
    ((toSkeleton_eq_toSkeleton_iff.mpr ⟨originalDPicExtKernelRecoveryIso1 k x y e⟩).trans
      (dpicResolvingRepresentative_class (dgAlgebra (data1 k)) y))

def originalReverseHomFunctor2 :
    (DerivedBimodule (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4)))ᵒᵖ ⥤ DerivedBimodule (oppositeAlgebra (dgAlgebra (data2 k))) (oppositeAlgebra (dgAlgebra (data2 k))) :=
  reverseHomFunctor (koszulBimodule2 k) (koszulOppositeTarget2_isKInjective k)

def originalDPicOppositeBidualIso2 (x : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k))) :
    (toDerivedBimodule (oppositeAlgebra (dgAlgebra (data2 k))) (oppositeAlgebra (dgAlgebra (data2 k)))).obj
      ((bimoduleOppositeFunctor (dgAlgebra (data2 k)) (dgAlgebra (data2 k))).obj (dpicResolvingRepresentative (dgAlgebra (data2 k)) x)) ≅
    (toDerivedBimodule (oppositeAlgebra (dgAlgebra (data2 k))) (oppositeAlgebra (dgAlgebra (data2 k)))).obj
      ((reverseHomStrict (koszulBimodule2 k)).obj (Opposite.op (originalDPicHomKernel2 k x))) :=
  fullOppositeBidualDerivedIso (koszulBimodule2 k) (canonicalBidualRegular2_quasiIso k) _
    (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_compact _ x)

def originalDPicHomKernelRecoveryIso2 (x y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k)))
    (e : (toDerivedBimodule (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4))).obj (originalDPicHomKernel2 k x) ≅
      (toDerivedBimodule (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4))).obj (originalDPicHomKernel2 k y)) :
    (toDerivedBimodule (dgAlgebra (data2 k)) (dgAlgebra (data2 k))).obj (dpicResolvingRepresentative (dgAlgebra (data2 k)) x) ≅
      (toDerivedBimodule (dgAlgebra (data2 k)) (dgAlgebra (data2 k))).obj (dpicResolvingRepresentative (dgAlgebra (data2 k)) y) :=
  fullHomKernelRecoveryIso (koszulBimodule2 k) (canonicalBidualRegular2_quasiIso k)
    (koszulOppositeTarget2_isKInjective k) _ _
    (dpicResolvingRepresentative_projective _ x) (dpicResolvingRepresentative_projective _ y)
    (dpicResolvingRepresentative_compact _ x) (dpicResolvingRepresentative_compact _ y) e

def originalDPicExtKernelRecoveryIso2 (x y : MaoLuDerivedTensor.DPic (dgAlgebra (data2 k)))
    (e : (toDerivedBimodule (constantAlgebra (R := k) (Truncated k 4)) (constantAlgebra (R := k) (Truncated k 4))).obj (originalDPicExtKernel2 k x) ≅
      (toDerivedBimodule (constantAlgebra (R := k) (Truncated k 4)) (constantAlgebra (R := k) (Truncated k 4))).obj (originalDPicExtKernel2 k y)) :
    (toDerivedBimodule (dgAlgebra (data2 k)) (dgAlgebra (data2 k))).obj (dpicResolvingRepresentative (dgAlgebra (data2 k)) x) ≅
      (toDerivedBimodule (dgAlgebra (data2 k)) (dgAlgebra (data2 k))).obj (dpicResolvingRepresentative (dgAlgebra (data2 k)) y) :=
  originalDPicHomKernelRecoveryIso2 k x y
    ((originalFullDerivedTensorHomRecoveryIso2 k x).symm ≪≫
      (MaoLuDerivedPairs.derivedTensor (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4)) (constantAlgebra (R := k) (Truncated k 4))).mapIso
        ((Iso.refl ((toDerivedBimodule (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4))).obj (koszulBimodule2 k))).prod e) ≪≫
      originalFullDerivedTensorHomRecoveryIso2 k y)

theorem originalExtKernelDPic2_injective : Function.Injective (originalExtKernelDPic2 k) := by
  intro x y h
  have hc : toSkeleton ((toDerivedBimodule (constantAlgebra (R := k) (Truncated k 4)) (constantAlgebra (R := k) (Truncated k 4))).obj (originalDPicExtKernel2 k x)) =
      toSkeleton ((toDerivedBimodule (constantAlgebra (R := k) (Truncated k 4)) (constantAlgebra (R := k) (Truncated k 4))).obj (originalDPicExtKernel2 k y)) :=
    (originalExtKernelDPic2_class k x).symm.trans
      ((congrArg Units.val h).trans (originalExtKernelDPic2_class k y))
  obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.mp hc
  apply Units.ext
  exact (dpicResolvingRepresentative_class (dgAlgebra (data2 k)) x).symm.trans
    ((toSkeleton_eq_toSkeleton_iff.mpr ⟨originalDPicExtKernelRecoveryIso2 k x y e⟩).trans
      (dpicResolvingRepresentative_class (dgAlgebra (data2 k)) y))

end
end MaoLuKernelRecovery
