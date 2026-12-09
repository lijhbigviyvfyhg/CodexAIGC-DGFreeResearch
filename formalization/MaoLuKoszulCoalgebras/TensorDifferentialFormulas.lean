import MaoLuKoszulCoalgebras.TensorTwistedModules

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open scoped TensorProduct
noncomputable section
variable {k : Type} [Field k] {A : DGAlgebra.Algebra k}

theorem pairTensor_d_tmul (c : MaurerPair A) (p : ℤ) (a : A.X.X p)
    (x : DualTruncated k 3) :
    (pairTensorModule c).X.d p (p+1) (a⊗ₜ[k]x)=
      A.X.d p (p+1) a⊗ₜ[k]x-
        p.negOnePow • rightTwistingTerm A (pairTwistingLinear k c) p a x := by
  have he : ((pairTensorModule c).X.d p (p+1)).hom.comp
      (TensorProduct.mk k (A.X.X p) (DualTruncated k 3) a)=
      twistingDifferentialOnElement A (pairTwistingLinear k c) p a := by
    apply (dualTruncatedBasis k 3).ext
    intro j
    exact pairTensor_d_basis c p a j
  exact LinearMap.congr_fun he x

theorem tripleTensor_d_tmul (c : MaurerTriple A) (p : ℤ) (a : A.X.X p)
    (x : DualTruncated k 4) :
    (tripleTensorModule c).X.d p (p+1) (a⊗ₜ[k]x)=
      A.X.d p (p+1) a⊗ₜ[k]x-
        p.negOnePow • rightTwistingTerm A (tripleTwistingLinear k c) p a x := by
  have he : ((tripleTensorModule c).X.d p (p+1)).hom.comp
      (TensorProduct.mk k (A.X.X p) (DualTruncated k 4) a)=
      twistingDifferentialOnElement A (tripleTwistingLinear k c) p a := by
    apply (dualTruncatedBasis k 4).ext
    intro j
    exact tripleTensor_d_basis c p a j
  exact LinearMap.congr_fun he x

end
end MaoLuKoszulCoalgebras
