import MaoLuKoszulCoalgebras.TensorDifferentialFormulas
import MaoLuKoszulCoalgebras.EnvelopingTwistingMaps

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open scoped TensorProduct
noncomputable section
variable {k : Type} [Field k] {A : DGAlgebra.Algebra k}

theorem pairTensor_enveloping_d (t : MaurerPair A) (p : ℤ)
    (a : (enveloping A A).X.X p) (c : DualTruncated k 3) :
    (pairTensorModule (envelopingMaurerPair t)).X.d p (p+1) (a⊗ₜ[k]c)=
      (enveloping A A).X.d p (p+1) a⊗ₜ[k]c-
        p.negOnePow • rightTwistingTerm (enveloping A A)
          ((oddDifferenceLinear A).comp (pairTwistingLinear k t)) p a c := by
  have he := pairTensor_d_tmul (envelopingMaurerPair t) p a c
  rw [pairTwisting_enveloping] at he
  exact he

theorem tripleTensor_enveloping_d (t : MaurerTriple A) (p : ℤ)
    (a : (enveloping A A).X.X p) (c : DualTruncated k 4) :
    (tripleTensorModule (envelopingMaurerTriple t)).X.d p (p+1) (a⊗ₜ[k]c)=
      (enveloping A A).X.d p (p+1) a⊗ₜ[k]c-
        p.negOnePow • rightTwistingTerm (enveloping A A)
          ((oddDifferenceLinear A).comp (tripleTwistingLinear k t)) p a c := by
  have he := tripleTensor_d_tmul (envelopingMaurerTriple t) p a c
  rw [tripleTwisting_enveloping] at he
  exact he

end
end MaoLuKoszulCoalgebras
