import MaoLuA1Diagonal.SingleTwist

namespace MaoLuA1Diagonal
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]
set_option maxHeartbeats 300000

def rawTensorDifferential (D : DGData R) : RawTensor R →ₗ[R] RawTensor R :=
  TensorProduct.map D.d LinearMap.id+TensorProduct.map (signMap R).toLinearMap D.d

theorem rawTensorDifferential_tmul (D : DGData R) (a b : A R) :
    rawTensorDifferential D (a ⊗ₜ[R] b)=D.d a ⊗ₜ[R] b+signMap R a ⊗ₜ[R] D.d b := rfl

theorem tensorUnderlying_d (D : DGData R) (p q : ℤ) (h : p+1=q)
    (x : (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) :
    tensorUnderlying D q ((enveloping (dgAlgebra D) (dgAlgebra D)).X.d p q x)=
      rawTensorDifferential D (tensorUnderlying D p x) := by
  have he : (tensorUnderlying D q).comp
      ((enveloping (dgAlgebra D) (dgAlgebra D)).X.d p q).hom=
      (rawTensorDifferential D).comp (tensorUnderlying D p) := by
    apply tensor_component_ext (K:=(dgAlgebra D).X) (L:=(dgAlgebra D).X)
    intro i j hij a b
    change tensorUnderlying D q (((dgAlgebra D).X ⊗ (dgAlgebra D).X).d p q
      (tmul (dgAlgebra D).X (dgAlgebra D).X i j p hij a b))=
      rawTensorDifferential D (tensorUnderlying D p
        (tmul (dgAlgebra D).X (dgAlgebra D).X i j p hij a b))
    rw [tmul_d _ _ i j p q hij h,map_add,linear_map_units,tensorUnderlying_tmul,
      tensorUnderlying_tmul,tensorUnderlying_tmul,rawTensorDifferential_tmul]
    have ha : ((dgAlgebra D).X.d i (i+1) a).val=D.d a.val := algebraComplex_d D i a
    have hb : ((dgAlgebra D).X.d j (j+1) b).val=D.d b.val := algebraComplex_d D j b
    rw [ha,hb,sign_zDegree a.property,TensorProduct.smul_tmul']
  exact LinearMap.congr_fun he x

theorem rawTwistDifferential_eq (x : RawTensor R) :
    rawTwistDifferential x=rawTensorDifferential (data1 R) x+rawBoundaryTerm 1 (rawSignLeft x) := by
  have he : rawTwistDifferential (R:=R)=rawTensorDifferential (data1 R)+
      (rawBoundaryTerm 1).comp rawSignLeft := by
    apply TensorProduct.ext'
    intro a b
    change rawTwistDifferential (a ⊗ₜ[R] b)=rawTensorDifferential (data1 R) (a ⊗ₜ[R] b)+
      rawBoundaryTerm 1 (rawSignLeft (a ⊗ₜ[R] b))
    rw [rawTwistDifferential_tmul,rawTensorDifferential_tmul,rawSignLeft_tmul,rawBoundaryTerm_tmul,
      TensorProduct.tmul_sub]
    dsimp only [data1]
    abel
  exact LinearMap.congr_fun he x

theorem nativeTwistDifferential_underlying (p q : ℤ) (h : p+1=q) (x : (E1 R).X.X p) :
    tensorUnderlying (data1 R) q ((Q1 R).X.d p q x)=
      rawTwistDifferential (tensorUnderlying (data1 R) p x) := by
  rw [rawTwistDifferential_eq]
  change tensorUnderlying (data1 R) q
    ((singleTwist (E1 R) (bDifference R) (bDifference_square R)).X.d p q x)=_
  rw [singleTwist_d _ _ _ p q h,map_add,tensorUnderlying_d _ p q h]
  exact congrArg (rawTensorDifferential (data1 R) (tensorUnderlying (data1 R) p x)+·)
    (regularRightOperator_underlying (data1 R) 1 p q h x)

end
end MaoLuA1Diagonal
