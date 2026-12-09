import MaoLuKoszulCoalgebras.CoordinateComplexes
import MaoLuKoszulCoalgebras.TwistingTerms
import MaoLuCY.DualDifferential

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual MaoLuCY
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 600000
variable {k : Type} [Field k] {A : DGAlgebra.Algebra k}

def pairTensorModule (c : MaurerPair A) : LeftModule A :=
  tensorCoordinateModule 3 (pairCellData c).source (fun _ => Iso.refl _)

def pairTensorIso (c : MaurerPair A) : pairTensorModule c≅(pairCellData c).source :=
  tensorCoordinateModuleIso 3 (pairCellData c).source (fun _ => Iso.refl _)

def tripleTensorModule (c : MaurerTriple A) : LeftModule A :=
  tensorCoordinateModule 4 (tripleCellData c).source (fun _ => Iso.refl _)

def tripleTensorIso (c : MaurerTriple A) : tripleTensorModule c≅(tripleCellData c).source :=
  tensorCoordinateModuleIso 4 (tripleCellData c).source (fun _ => Iso.refl _)

theorem pairTensor_d_coordinates (c : MaurerPair A) (p q : ℤ)
    (x : A.X.X p⊗[k]DualTruncated k 3) :
    tensorBasisCoefficients k 3 (A.X.X q) ((pairTensorModule c).X.d p q x)=
      (pairCellData c).source.X.d p q (tensorBasisCoefficients k 3 (A.X.X p) x) := by
  exact (congrArg (fun f : (pairTensorModule c).X.X p⟶(pairCellData c).source.X.X q => f x)
    ((pairTensorIso c).hom.hom.comm p q)).symm

theorem tripleTensor_d_coordinates (c : MaurerTriple A) (p q : ℤ)
    (x : A.X.X p⊗[k]DualTruncated k 4) :
    tensorBasisCoefficients k 4 (A.X.X q) ((tripleTensorModule c).X.d p q x)=
      (tripleCellData c).source.X.d p q (tensorBasisCoefficients k 4 (A.X.X p) x) := by
  exact (congrArg (fun f : (tripleTensorModule c).X.X p⟶(tripleCellData c).source.X.X q => f x)
    ((tripleTensorIso c).hom.hom.comm p q)).symm

/-- The transported differential is the actual coalgebra twisting formula. -/
theorem pairTensor_d_basis (c : MaurerPair A) (p : ℤ) (a : A.X.X p) (j : Fin 3) :
    (pairTensorModule c).X.d p (p+1) (a⊗ₜ[k]dualTruncatedBasis k 3 j)=
      A.X.d p (p+1) a⊗ₜ[k]dualTruncatedBasis k 3 j-
        p.negOnePow • rightTwistingTerm A (pairTwistingLinear k c) p a
          (dualTruncatedBasis k 3 j) := by
  apply (tensorBasisCoefficients k 3 (A.X.X (p+1))).injective
  rw [pairTensor_d_coordinates,tensorBasisCoefficients_basis]
  have hj : j=0 ∨ j=1 ∨ j=2 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl <;>
    simp only [pair_rightTwisting_zero,pair_rightTwisting_one,pair_rightTwisting_two,
      smul_zero,sub_zero,smul_neg,smul_sub,sub_neg_eq_add,LinearEquiv.map_add,tensorBasisCoefficients_sub,tensorBasisCoefficients_neg,
      tensorBasisCoefficients_units,tensorBasisCoefficients_basis]
  all_goals
    funext i
    rw [pairSource_d]
    fin_cases i <;>
      simp [Pi.single_apply,tensorBasisCoefficients_basis]
  all_goals
    try (erw [regularRightOperator_v]; simp)

theorem tripleTensor_d_basis (c : MaurerTriple A) (p : ℤ) (a : A.X.X p) (j : Fin 4) :
    (tripleTensorModule c).X.d p (p+1) (a⊗ₜ[k]dualTruncatedBasis k 4 j)=
      A.X.d p (p+1) a⊗ₜ[k]dualTruncatedBasis k 4 j-
        p.negOnePow • rightTwistingTerm A (tripleTwistingLinear k c) p a
          (dualTruncatedBasis k 4 j) := by
  apply (tensorBasisCoefficients k 4 (A.X.X (p+1))).injective
  rw [tripleTensor_d_coordinates,tensorBasisCoefficients_basis]
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl | rfl <;>
    simp only [triple_rightTwisting_zero,triple_rightTwisting_one,triple_rightTwisting_two,
      triple_rightTwisting_three,smul_zero,sub_zero,smul_neg,smul_sub,sub_neg_eq_add,
      LinearEquiv.map_add,tensorBasisCoefficients_sub,tensorBasisCoefficients_neg,
      tensorBasisCoefficients_units,tensorBasisCoefficients_basis]
  all_goals
    funext i
    rw [tripleSource_d]
    fin_cases i <;>
      simp [Pi.single_apply,tensorBasisCoefficients_basis]
  all_goals
    try (erw [regularRightOperator_v]; simp)
  all_goals abel

end
end MaoLuKoszulCoalgebras

