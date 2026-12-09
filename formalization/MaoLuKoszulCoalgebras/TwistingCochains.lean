import MaoLuKoszulCoalgebras.Coaugmentation
import MaoLuDual.DiagonalCoefficients

namespace MaoLuKoszulCoalgebras
open Module CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open scoped TensorProduct
noncomputable section
variable {k C : Type} [Field k] [AddCommGroup C] [Module k C]

/-- Actual multiplication of the degree-one pieces into degree two. -/
def degreeOneProduct (A : DGAlgebra.Algebra k) :
    A.X.X 1⊗[k]A.X.X 1→ₗ[k]A.X.X 2 :=
  ((ιTensorObj A.X A.X 1 1 2 (by omega)) ≫ (multiplication A).f 2).hom

@[simp] theorem degreeOneProduct_apply (A : DGAlgebra.Algebra k)
    (x y : A.X.X 1) : degreeOneProduct A (x⊗ₜ[k]y)=mulElem A 1 1 2 (by omega) x y := rfl

/-- A normalized degree-one twisting map from a coalgebra placed in degree zero,
with zero differential. The Maurer--Cartan equation uses actual DG multiplication. -/
structure DegreeZeroTwistingCochain [Coalgebra k C]
    (A : DGAlgebra.Algebra k) (η : k→ₗc[k]C) where
  toLinearMap : C→ₗ[k]A.X.X 1
  normalized : toLinearMap.comp η.toLinearMap=0
  maurer_cartan : (A.X.d 1 2).hom.comp toLinearMap+
    (degreeOneProduct A).comp ((TensorProduct.map toLinearMap toLinearMap).comp
      (Coalgebra.comul : C→ₗ[k]C⊗[k]C))=0

variable (k : Type) [Field k]

def pairTwistingLinear {A : DGAlgebra.Algebra k} (c : MaurerPair A) :
    DualTruncated k 3→ₗ[k]A.X.X 1 :=
  (dualTruncatedBasis k 3).constr k (fun i => if i=0 then 0 else if i=1 then -c.z else -c.a)

@[simp] theorem pairTwisting_zero {A : DGAlgebra.Algebra k} (c : MaurerPair A) :
    pairTwistingLinear k c (dualTruncatedBasis k 3 0)=0 := by
  rw [pairTwistingLinear,Basis.constr_basis]
  simp

@[simp] theorem pairTwisting_one {A : DGAlgebra.Algebra k} (c : MaurerPair A) :
    pairTwistingLinear k c (dualTruncatedBasis k 3 1)= -c.z := by
  rw [pairTwistingLinear,Basis.constr_basis]
  simp

@[simp] theorem pairTwisting_two {A : DGAlgebra.Algebra k} (c : MaurerPair A) :
    pairTwistingLinear k c (dualTruncatedBasis k 3 2)= -c.a := by
  rw [pairTwistingLinear,Basis.constr_basis]
  simp

def pairTwistingCochain {A : DGAlgebra.Algebra k} (c : MaurerPair A) :
    DegreeZeroTwistingCochain A (dualTruncatedCoaugmentation3 k) where
  toLinearMap := pairTwistingLinear k c
  normalized := by
    apply LinearMap.ext
    intro r
    change pairTwistingLinear k c (r • dualTruncatedBasis k 3 0)=0
    simp
  maurer_cartan := by
    apply (dualTruncatedBasis k 3).ext
    intro i
    fin_cases i <;>
      simp [LinearMap.add_apply,LinearMap.comp_apply,comul3_zero,comul3_one,comul3_two,
        c.dz,c.da]

def tripleTwistingLinear {A : DGAlgebra.Algebra k} (c : MaurerTriple A) :
    DualTruncated k 4→ₗ[k]A.X.X 1 :=
  (dualTruncatedBasis k 4).constr k (fun i =>
    if i=0 then 0 else if i=1 then -c.z else if i=2 then -c.a else -c.b)

@[simp] theorem tripleTwisting_zero {A : DGAlgebra.Algebra k} (c : MaurerTriple A) :
    tripleTwistingLinear k c (dualTruncatedBasis k 4 0)=0 := by
  rw [tripleTwistingLinear,Basis.constr_basis]
  simp

@[simp] theorem tripleTwisting_one {A : DGAlgebra.Algebra k} (c : MaurerTriple A) :
    tripleTwistingLinear k c (dualTruncatedBasis k 4 1)= -c.z := by
  rw [tripleTwistingLinear,Basis.constr_basis]
  simp

@[simp] theorem tripleTwisting_two {A : DGAlgebra.Algebra k} (c : MaurerTriple A) :
    tripleTwistingLinear k c (dualTruncatedBasis k 4 2)= -c.a := by
  rw [tripleTwistingLinear,Basis.constr_basis]
  simp

@[simp] theorem tripleTwisting_three {A : DGAlgebra.Algebra k} (c : MaurerTriple A) :
    tripleTwistingLinear k c (dualTruncatedBasis k 4 3)= -c.b := by
  rw [tripleTwistingLinear,Basis.constr_basis]
  simp

def tripleTwistingCochain {A : DGAlgebra.Algebra k} (c : MaurerTriple A) :
    DegreeZeroTwistingCochain A (dualTruncatedCoaugmentation4 k) where
  toLinearMap := tripleTwistingLinear k c
  normalized := by
    apply LinearMap.ext
    intro r
    change tripleTwistingLinear k c (r • dualTruncatedBasis k 4 0)=0
    simp
  maurer_cartan := by
    apply (dualTruncatedBasis k 4).ext
    intro i
    fin_cases i <;>
      simp [LinearMap.add_apply,LinearMap.comp_apply,comul4_zero,comul4_one,comul4_two,comul4_three,
        c.dz,c.da,c.db] <;> abel

def paperTwisting1 : DegreeZeroTwistingCochain (MaoLuExt.dgAlgebra (MaoLuDG.data1 k))
    (dualTruncatedCoaugmentation3 k) := pairTwistingCochain k (paperMaurerPair1 k)

def paperTwisting2 : DegreeZeroTwistingCochain (MaoLuExt.dgAlgebra (MaoLuDG.data2 k))
    (dualTruncatedCoaugmentation4 k) := tripleTwistingCochain k (paperMaurerTriple2 k)

end
end MaoLuKoszulCoalgebras
