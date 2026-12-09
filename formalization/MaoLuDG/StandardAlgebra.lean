import CodexAIGC.TensorQuotient
import Mathlib.Algebra.FreeAlgebra

/-! Connect the imported finite-word coefficient quotient to Mathlib's standard algebra hierarchy.
No ring identity or universal property is assumed: all quotient laws come from the imported proofs. -/

namespace MaoLuDG
open CodexAIGC

instance coeffRingOfCommRing (R : Type) [CommRing R] : KoszulSparseDerivation.CoeffRing R where
  zero := 0
  one := 1
  add := (·+·)
  mul := (·*·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_right_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := mul_add
  right_distrib := add_mul
  neg_neg := neg_neg
  neg_add := neg_add
  neg_mul := fun a b => (neg_mul a b).symm
  mul_neg := fun a b => (mul_neg a b).symm

abbrev Tensor (R L : Type) [CommRing R] [DecidableEq L] := TensorQuotient.TensorQuot R L

instance tensorRing (R L : Type) [CommRing R] [DecidableEq L] : Ring (Tensor R L) where
  add := TensorQuotient.quotientAdd
  zero := TensorQuotient.quotientZero
  neg := TensorQuotient.quotientNeg
  mul := TensorQuotient.quotientMul
  one := TensorQuotient.quotientOne
  add_assoc := TensorQuotient.quotient_add_assoc
  add_comm := TensorQuotient.quotient_add_comm
  zero_add := TensorQuotient.quotient_zero_add
  add_zero := TensorQuotient.quotient_add_zero
  neg_add_cancel := TensorQuotient.quotient_add_left_neg
  mul_assoc := TensorQuotient.quotient_mul_assoc
  one_mul := TensorQuotient.quotient_one_mul
  mul_one := TensorQuotient.quotient_mul_one
  zero_mul := TensorQuotient.quotient_zero_mul
  mul_zero := TensorQuotient.quotient_mul_zero
  left_distrib := TensorQuotient.quotient_left_distrib
  right_distrib := TensorQuotient.quotient_right_distrib
  nsmul := nsmulRec
  zsmul := zsmulRec

def scalarHom (R L : Type) [CommRing R] [DecidableEq L] : R →+* Tensor R L where
  toFun := TensorQuotient.scalar
  map_zero' := TensorQuotient.scalar_zero
  map_one' := TensorQuotient.scalar_one
  map_add' := TensorQuotient.scalar_add
  map_mul' := TensorQuotient.scalar_mul

instance tensorAlgebra (R L : Type) [CommRing R] [DecidableEq L] : Algebra R (Tensor R L) where
  smul r x := scalarHom R L r * x
  algebraMap := scalarHom R L
  commutes' := TensorQuotient.scalar_central
  smul_def' _ _ := rfl

def standardNCAlgebra (R A : Type) [CommRing R] [Ring A] [Algebra R A] : TensorQuotient.NCAlgebra R A where
  zero := 0
  one := 1
  add := (·+·)
  neg := Neg.neg
  mul := (·*·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_zero := add_zero
  add_left_neg := neg_add_cancel
  add_right_neg := add_neg_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := mul_add
  right_distrib := add_mul
  neg_add := neg_add
  neg_mul := fun a b => (neg_mul a b).symm
  scalar := algebraMap R A
  scalar_zero := map_zero _
  scalar_one := map_one _
  scalar_add := map_add _
  scalar_neg := map_neg _
  scalar_mul := map_mul _
  scalar_central := Algebra.commutes' (R:=R) (A:=A)

def quotientLift {R L A : Type} [CommRing R] [DecidableEq L] [Ring A] [Algebra R A]
    (f : L → A) : Tensor R L →ₐ[R] A where
  toFun := TensorQuotient.quotientEval (standardNCAlgebra R A) f
  map_zero' := TensorQuotient.quotientEval_zero _ _
  map_one' := TensorQuotient.quotientEval_one _ _
  map_add' := TensorQuotient.quotientEval_add _ _
  map_mul' := TensorQuotient.quotientEval_mul _ _
  commutes' := TensorQuotient.quotientEval_scalar _ _

@[simp] theorem quotientLift_generator {R L A : Type} [CommRing R] [DecidableEq L] [Ring A] [Algebra R A]
    (f : L → A) (a : L) : quotientLift (R:=R) f (TensorQuotient.generator a) = f a :=
  TensorQuotient.quotientEval_generator (standardNCAlgebra R A) f a

def algHomToTensorHom {R L A : Type} [CommRing R] [DecidableEq L] [Ring A] [Algebra R A]
    (f : Tensor R L →ₐ[R] A) : TensorQuotient.TensorHom (Letter:=L) (standardNCAlgebra R A) where
  toFun := f
  map_zero := map_zero f
  map_one := map_one f
  map_add := map_add f
  map_neg := map_neg f
  map_mul := map_mul f
  map_scalar := f.commutes

theorem tensor_algHom_ext {R L A : Type} [CommRing R] [DecidableEq L] [Ring A] [Algebra R A]
    {f g : Tensor R L →ₐ[R] A}
    (h : ∀ a : L, f (TensorQuotient.generator a) = g (TensorQuotient.generator a)) : f = g := by
  apply AlgHom.ext
  intro x
  have hf := (algHomToTensorHom f).eq_canonical (standardNCAlgebra R A)
    (fun a => f (TensorQuotient.generator a)) (fun _ => rfl) x
  have hg := (algHomToTensorHom g).eq_canonical (standardNCAlgebra R A)
    (fun a => f (TensorQuotient.generator a)) (fun a => (h a).symm) x
  exact hf.trans hg.symm

def toFree (R L : Type) [CommRing R] [DecidableEq L] : Tensor R L →ₐ[R] FreeAlgebra R L :=
  quotientLift (FreeAlgebra.ι R)

def fromFree (R L : Type) [CommRing R] [DecidableEq L] : FreeAlgebra R L →ₐ[R] Tensor R L :=
  FreeAlgebra.lift R (TensorQuotient.generator (R:=R))

@[simp] theorem toFree_generator (R L : Type) [CommRing R] [DecidableEq L] (a : L) :
    toFree R L (TensorQuotient.generator a) = FreeAlgebra.ι R a := quotientLift_generator _ _

@[simp] theorem fromFree_generator (R L : Type) [CommRing R] [DecidableEq L] (a : L) :
    fromFree R L (FreeAlgebra.ι R a) = TensorQuotient.generator a := by simp [fromFree]

theorem toFree_fromFree (R L : Type) [CommRing R] [DecidableEq L] :
    (toFree R L).comp (fromFree R L) = AlgHom.id R (FreeAlgebra R L) := by
  apply FreeAlgebra.hom_ext
  funext a; simp

theorem fromFree_toFree (R L : Type) [CommRing R] [DecidableEq L] :
    (fromFree R L).comp (toFree R L) = AlgHom.id R (Tensor R L) := by
  apply tensor_algHom_ext
  intro a; simp

def tensorEquivFree (R L : Type) [CommRing R] [DecidableEq L] : Tensor R L ≃ₐ[R] FreeAlgebra R L where
  toFun := toFree R L
  invFun := fromFree R L
  left_inv x := DFunLike.congr_fun (fromFree_toFree R L) x
  right_inv x := DFunLike.congr_fun (toFree_fromFree R L) x
  map_mul' := map_mul (toFree R L)
  map_add' := map_add (toFree R L)
  commutes' := (toFree R L).commutes

@[simp] theorem tensorEquivFree_generator (R L : Type) [CommRing R] [DecidableEq L] (a : L) :
    tensorEquivFree R L (TensorQuotient.generator a) = FreeAlgebra.ι R a := toFree_generator R L a

@[simp] theorem tensorEquivFree_symm_generator (R L : Type) [CommRing R] [DecidableEq L] (a : L) :
    (tensorEquivFree R L).symm (FreeAlgebra.ι R a) = TensorQuotient.generator a := fromFree_generator R L a

end MaoLuDG
