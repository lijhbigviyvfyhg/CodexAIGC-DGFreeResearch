import MaoLuDG.StandardAlgebra

namespace MaoLuDG
open CodexAIGC

variable {R L : Type} [CommRing R] [DecidableEq L]

def quotientDLinear (parity : L → Bool) (delta : L → KoszulSparseDerivation.Poly R L) :
    Tensor R L →ₗ[R] Tensor R L where
  toFun := TensorQuotient.quotientD parity delta
  map_add' := TensorQuotient.quotientD_add parity delta
  map_smul' r x := TensorQuotient.quotientD_scalar parity delta r x

/-- The imported, proved Koszul derivation transported to the actual standard free algebra. -/
def freeD (parity : L → Bool) (delta : L → KoszulSparseDerivation.Poly R L) :
    FreeAlgebra R L →ₗ[R] FreeAlgebra R L :=
  (tensorEquivFree R L).toLinearMap.comp
    ((quotientDLinear parity delta).comp (tensorEquivFree R L).symm.toLinearMap)

def freeTwist (parity : L → Bool) (x : FreeAlgebra R L) : FreeAlgebra R L :=
  tensorEquivFree R L (TensorQuotient.quotientTwist parity ((tensorEquivFree R L).symm x))

@[simp] theorem freeD_generator (parity : L → Bool)
    (delta : L → KoszulSparseDerivation.Poly R L) (a : L) :
    freeD parity delta (FreeAlgebra.ι R a) =
      tensorEquivFree R L (TensorQuotient.classOf (delta a)) := by
  change tensorEquivFree R L (TensorQuotient.quotientD parity delta
    ((tensorEquivFree R L).symm (FreeAlgebra.ι R a))) = _
  rw [tensorEquivFree_symm_generator,TensorQuotient.quotientD_generator]

theorem freeD_leibniz (parity : L → Bool) (delta : L → KoszulSparseDerivation.Poly R L)
    (x y : FreeAlgebra R L) :
    freeD parity delta (x*y) = freeD parity delta x*y + freeTwist parity x*freeD parity delta y := by
  change tensorEquivFree R L (TensorQuotient.quotientD parity delta
    ((tensorEquivFree R L).symm (x*y))) = _
  rw [map_mul,TensorQuotient.quotientD_leibniz,map_add,map_mul,map_mul]
  simp only [AlgEquiv.apply_symm_apply]
  rfl

theorem freeD_square_zero (parity : L → Bool) (delta : L → KoszulSparseDerivation.Poly R L)
    (hOdd : KoszulSparseDerivation.OddGeneratorMap parity delta)
    (hGenerators : KoszulSparseDerivation.SquareZeroOnGenerators parity delta)
    (x : FreeAlgebra R L) : freeD parity delta (freeD parity delta x) = 0 := by
  change tensorEquivFree R L (TensorQuotient.quotientD parity delta
    ((tensorEquivFree R L).symm (tensorEquivFree R L (TensorQuotient.quotientD parity delta
      ((tensorEquivFree R L).symm x))))) = 0
  rw [AlgEquiv.symm_apply_apply]
  rw [TensorQuotient.quotientD_square_zero_of_generators parity delta hOdd
    ((TensorQuotient.quotientSquareZeroOnGenerators_iff parity delta).mpr hGenerators)]
  exact map_zero _

theorem classOf_scale (r : R) (p : KoszulSparseDerivation.Poly R L) :
    TensorQuotient.classOf (KoszulSparseDerivation.scalePoly r p) = r • TensorQuotient.classOf p := by
  change TensorQuotient.classOf _ =
    TensorQuotient.classOf (KoszulSparseDerivation.mulPoly (KoszulSparseDerivation.singleton r []) p)
  rw [KoszulSparseDerivation.singleton_eq_scalePoly_singleton_one,
    ← KoszulSparseDerivation.scalePoly_mulPoly_left,KoszulSparseDerivation.mulPoly_one_left]

end MaoLuDG
