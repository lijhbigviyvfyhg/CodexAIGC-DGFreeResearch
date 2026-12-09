import MaoLuKoszulCoalgebras.TwistingCochains

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
noncomputable section
variable {k : Type} [Field k]

def oddDifferenceLinear (A : DGAlgebra.Algebra k) : A.X.X 1→ₗ[k](enveloping A A).X.X 1 where
  toFun := oddDifference A
  map_add' := oddDifference_add A
  map_smul' r x := by
    change (envelopingLeftMap A A).hom.f 1 (r • x)-
        (envelopingRightMap A A).hom.f 1 (r • x)=
      r • ((envelopingLeftMap A A).hom.f 1 x-(envelopingRightMap A A).hom.f 1 x)
    rw [((envelopingLeftMap A A).hom.f 1).hom.map_smul,
      ((envelopingRightMap A A).hom.f 1).hom.map_smul,smul_sub]

@[simp] theorem oddDifferenceLinear_apply (A : DGAlgebra.Algebra k) (a : A.X.X 1) :
    oddDifferenceLinear A a=oddDifference A a := rfl

theorem pairTwisting_enveloping {A : DGAlgebra.Algebra k} (c : MaurerPair A) :
    pairTwistingLinear k (envelopingMaurerPair c)=
      (oddDifferenceLinear A).comp (pairTwistingLinear k c) := by
  apply (dualTruncatedBasis k 3).ext
  intro j
  have hj : j=0 ∨ j=1 ∨ j=2 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl
  · erw [pairTwisting_zero,LinearMap.comp_apply,pairTwisting_zero]
    exact (_root_.map_zero _).symm
  · erw [pairTwisting_one,LinearMap.comp_apply,pairTwisting_one,_root_.map_neg]
    rfl
  · erw [pairTwisting_two,LinearMap.comp_apply,pairTwisting_two,_root_.map_neg]
    rfl

theorem tripleTwisting_enveloping {A : DGAlgebra.Algebra k} (c : MaurerTriple A) :
    tripleTwistingLinear k (envelopingMaurerTriple c)=
      (oddDifferenceLinear A).comp (tripleTwistingLinear k c) := by
  apply (dualTruncatedBasis k 4).ext
  intro j
  have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by fin_cases j <;> decide
  rcases hj with rfl | rfl | rfl | rfl
  · erw [tripleTwisting_zero,LinearMap.comp_apply,tripleTwisting_zero]
    exact (_root_.map_zero _).symm
  · erw [tripleTwisting_one,LinearMap.comp_apply,tripleTwisting_one,_root_.map_neg]
    rfl
  · erw [tripleTwisting_two,LinearMap.comp_apply,tripleTwisting_two,_root_.map_neg]
    rfl
  · erw [tripleTwisting_three,LinearMap.comp_apply,tripleTwisting_three,_root_.map_neg]
    rfl

end
end MaoLuKoszulCoalgebras
