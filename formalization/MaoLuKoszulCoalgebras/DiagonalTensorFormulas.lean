import MaoLuKoszulCoalgebras.DiagonalTensorComparison
import MaoLuKoszulCoalgebras.EnvelopingTensorDifferentials
import MaoLuKoszulCoalgebras.CounitCoordinates

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open scoped TensorProduct
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1000000
variable (k : Type) [Field k]

theorem coalgebraDiagonalAugmentation1_tmul (q : ℤ)
    (a : (enveloping (MaoLuA1Diagonal.A1 k) (MaoLuA1Diagonal.A1 k)).X.X q)
    (c : DualTruncated k 3) :
    (coalgebraDiagonalAugmentation1 k).hom.f q (a⊗ₜ[k]c)=
      dualTruncatedCounit k 3 c • (multiplication (MaoLuA1Diagonal.A1 k)).f q a := by
  change (diagonalFiniteAugmentation3 (paperMaurerPair1 k)).hom.f q
    (tensorBasisCoefficients k 3 _ (a⊗ₜ[k]c))=_
  rw [diagonalFiniteAugmentation3_apply,tensorBasisCoefficients_tmul,
    ← dualTruncatedCounit_repr]
  exact ((multiplication (MaoLuA1Diagonal.A1 k)).f q).hom.map_smul _ _

theorem coalgebraDiagonalAugmentation2_tmul (q : ℤ)
    (a : (enveloping (MaoLuFreeDiagonal.A2 k) (MaoLuFreeDiagonal.A2 k)).X.X q)
    (c : DualTruncated k 4) :
    (coalgebraDiagonalAugmentation2 k).hom.f q (a⊗ₜ[k]c)=
      dualTruncatedCounit k 4 c • (multiplication (MaoLuFreeDiagonal.A2 k)).f q a := by
  change (diagonalFiniteAugmentation4 (paperMaurerTriple2 k)).hom.f q
    (tensorBasisCoefficients k 4 _ (a⊗ₜ[k]c))=_
  rw [diagonalFiniteAugmentation4_apply,tensorBasisCoefficients_tmul,
    ← dualTruncatedCounit_repr]
  exact ((multiplication (MaoLuFreeDiagonal.A2 k)).f q).hom.map_smul _ _

theorem coalgebraDiagonal1_d (p : ℤ)
    (a : (enveloping (MaoLuA1Diagonal.A1 k) (MaoLuA1Diagonal.A1 k)).X.X p)
    (c : DualTruncated k 3) :
    (coalgebraDiagonal1 k).X.d p (p+1) (a⊗ₜ[k]c)=
      (enveloping (MaoLuA1Diagonal.A1 k) (MaoLuA1Diagonal.A1 k)).X.d p (p+1) a⊗ₜ[k]c-
        p.negOnePow • rightTwistingTerm (enveloping (MaoLuA1Diagonal.A1 k) (MaoLuA1Diagonal.A1 k))
          ((oddDifferenceLinear (MaoLuA1Diagonal.A1 k)).comp (paperTwisting1 k).toLinearMap) p a c := by
  exact pairTensor_enveloping_d (paperMaurerPair1 k) p a c

theorem coalgebraDiagonal2_d (p : ℤ)
    (a : (enveloping (MaoLuFreeDiagonal.A2 k) (MaoLuFreeDiagonal.A2 k)).X.X p)
    (c : DualTruncated k 4) :
    (coalgebraDiagonal2 k).X.d p (p+1) (a⊗ₜ[k]c)=
      (enveloping (MaoLuFreeDiagonal.A2 k) (MaoLuFreeDiagonal.A2 k)).X.d p (p+1) a⊗ₜ[k]c-
        p.negOnePow • rightTwistingTerm (enveloping (MaoLuFreeDiagonal.A2 k) (MaoLuFreeDiagonal.A2 k))
          ((oddDifferenceLinear (MaoLuFreeDiagonal.A2 k)).comp (paperTwisting2 k).toLinearMap) p a c := by
  exact tripleTensor_enveloping_d (paperMaurerTriple2 k) p a c

end
end MaoLuKoszulCoalgebras
