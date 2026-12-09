import MaoLuKoszulCoalgebras.TwistingCochains
import MaoLuDual.RegularVectorMaps

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open scoped TensorProduct
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]

def rightMultiplyDegreeOne (A : DGAlgebra.Algebra k) (p : ℤ) (a : A.X.X p) :
    A.X.X 1→ₗ[k]A.X.X (p+1) where
  toFun x := mulElem A p 1 (p+1) rfl a x
  map_add' _ _ := mulElem_add_right A _ _ _ _ _ _ _
  map_smul' r x :=
    (congrArg ((multiplication A).f (p+1)) (tmul_smul_right A.X A.X p 1 (p+1) rfl r a x)).trans
      (((multiplication A).f (p+1)).hom.map_smul r _)

@[simp] theorem rightMultiplyDegreeOne_apply (A : DGAlgebra.Algebra k)
    (p : ℤ) (a : A.X.X p) (x : A.X.X 1) :
    rightMultiplyDegreeOne A p a x=mulElem A p 1 (p+1) rfl a x := rfl

def rightTwistingTerm [Coalgebra k C] (A : DGAlgebra.Algebra k)
    (τ : C→ₗ[k]A.X.X 1) (p : ℤ) (a : A.X.X p) : C→ₗ[k]A.X.X (p+1)⊗[k]C :=
  ((rightMultiplyDegreeOne A p a).comp τ).rTensor C ∘ₗ Coalgebra.comul

def twistingDifferentialOnElement [Coalgebra k C] (A : DGAlgebra.Algebra k)
    (τ : C→ₗ[k]A.X.X 1) (p : ℤ) (a : A.X.X p) : C→ₗ[k]A.X.X (p+1)⊗[k]C where
  toFun x := A.X.d p (p+1) a⊗ₜ[k]x-p.negOnePow • rightTwistingTerm A τ p a x
  map_add' x y := by
    rw [TensorProduct.tmul_add,_root_.map_add,smul_add]
    abel
  map_smul' r x := by
    simp [TensorProduct.tmul_smul,Units.smul_def,smul_sub]
    exact smul_comm _ _ _

theorem pair_rightTwisting_zero (A : DGAlgebra.Algebra k) (c : MaurerPair A)
    (p : ℤ) (a : A.X.X p) :
    rightTwistingTerm A (pairTwistingLinear k c) p a (dualTruncatedBasis k 3 0)=0 := by
  simp [rightTwistingTerm,comul3_zero,LinearMap.rTensor_tmul]

theorem pair_rightTwisting_one (A : DGAlgebra.Algebra k) (c : MaurerPair A)
    (p : ℤ) (a : A.X.X p) :
    rightTwistingTerm A (pairTwistingLinear k c) p a (dualTruncatedBasis k 3 1)=
      -(mulElem A p 1 (p+1) rfl a c.z⊗ₜ[k]dualTruncatedBasis k 3 0) := by
  simp [rightTwistingTerm,comul3_one,LinearMap.rTensor_tmul,TensorProduct.neg_tmul]

theorem pair_rightTwisting_two (A : DGAlgebra.Algebra k) (c : MaurerPair A)
    (p : ℤ) (a : A.X.X p) :
    rightTwistingTerm A (pairTwistingLinear k c) p a (dualTruncatedBasis k 3 2)=
      -(mulElem A p 1 (p+1) rfl a c.z⊗ₜ[k]dualTruncatedBasis k 3 1)-
        (mulElem A p 1 (p+1) rfl a c.a⊗ₜ[k]dualTruncatedBasis k 3 0) := by
  simp [rightTwistingTerm,comul3_two,LinearMap.rTensor_tmul,TensorProduct.neg_tmul,
    sub_eq_add_neg]

theorem triple_rightTwisting_zero (A : DGAlgebra.Algebra k) (c : MaurerTriple A)
    (p : ℤ) (a : A.X.X p) :
    rightTwistingTerm A (tripleTwistingLinear k c) p a (dualTruncatedBasis k 4 0)=0 := by
  simp [rightTwistingTerm,comul4_zero,LinearMap.rTensor_tmul]

theorem triple_rightTwisting_one (A : DGAlgebra.Algebra k) (c : MaurerTriple A)
    (p : ℤ) (a : A.X.X p) :
    rightTwistingTerm A (tripleTwistingLinear k c) p a (dualTruncatedBasis k 4 1)=
      -(mulElem A p 1 (p+1) rfl a c.z⊗ₜ[k]dualTruncatedBasis k 4 0) := by
  simp [rightTwistingTerm,comul4_one,LinearMap.rTensor_tmul,TensorProduct.neg_tmul]

theorem triple_rightTwisting_two (A : DGAlgebra.Algebra k) (c : MaurerTriple A)
    (p : ℤ) (a : A.X.X p) :
    rightTwistingTerm A (tripleTwistingLinear k c) p a (dualTruncatedBasis k 4 2)=
      -(mulElem A p 1 (p+1) rfl a c.z⊗ₜ[k]dualTruncatedBasis k 4 1)-
        (mulElem A p 1 (p+1) rfl a c.a⊗ₜ[k]dualTruncatedBasis k 4 0) := by
  simp [rightTwistingTerm,comul4_two,LinearMap.rTensor_tmul,TensorProduct.neg_tmul,
    sub_eq_add_neg]

theorem triple_rightTwisting_three (A : DGAlgebra.Algebra k) (c : MaurerTriple A)
    (p : ℤ) (a : A.X.X p) :
    rightTwistingTerm A (tripleTwistingLinear k c) p a (dualTruncatedBasis k 4 3)=
      -(mulElem A p 1 (p+1) rfl a c.z⊗ₜ[k]dualTruncatedBasis k 4 2)-
        (mulElem A p 1 (p+1) rfl a c.a⊗ₜ[k]dualTruncatedBasis k 4 1)-
          (mulElem A p 1 (p+1) rfl a c.b⊗ₜ[k]dualTruncatedBasis k 4 0) := by
  simp [rightTwistingTerm,comul4_three,LinearMap.rTensor_tmul,TensorProduct.neg_tmul,
    sub_eq_add_neg]

end
end MaoLuKoszulCoalgebras
