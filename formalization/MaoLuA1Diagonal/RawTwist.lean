import MaoLuA1Diagonal.HeadDegree

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
open scoped TensorProduct
noncomputable section
variable {R : Type} [CommRing R]

def rawTwistDifferential : RawTensor R →ₗ[R] RawTensor R :=
  TensorProduct.map (d1 R) LinearMap.id+
    TensorProduct.map ((rawRightMul (gen R 1)).comp (signMap R).toLinearMap) LinearMap.id+
    TensorProduct.map (signMap R).toLinearMap (d1 R-rawLeftMul (gen R 1))

def rawTwistHomotopy : RawTensor R →ₗ[R] RawTensor R :=
  TensorProduct.map (signMap R).toLinearMap (-(head 1))

theorem rawTwistDifferential_tmul (a b : A R) :
    rawTwistDifferential (a ⊗ₜ[R] b)=
      d1 R a ⊗ₜ[R] b+(signMap R a*gen R 1) ⊗ₜ[R] b+
        signMap R a ⊗ₜ[R] (d1 R b-gen R 1*b) := rfl

theorem rawTwistHomotopy_tmul (a b : A R) :
    rawTwistHomotopy (a ⊗ₜ[R] b)=signMap R a ⊗ₜ[R] (-head 1 b) := rfl

theorem raw_twist_contraction (x : RawTensor R) :
    rawTwistDifferential (rawTwistHomotopy x)+rawTwistHomotopy (rawTwistDifferential x)=x := by
  have he : rawTwistDifferential.comp (rawTwistHomotopy (R:=R))+
      rawTwistHomotopy.comp rawTwistDifferential=LinearMap.id := by
    apply TensorProduct.ext'
    intro a b
    change rawTwistDifferential (rawTwistHomotopy (a ⊗ₜ[R] b))+
      rawTwistHomotopy (rawTwistDifferential (a ⊗ₜ[R] b))=a ⊗ₜ[R] b
    rw [rawTwistHomotopy_tmul,rawTwistDifferential_tmul,rawTwistDifferential_tmul]
    simp only [map_add,rawTwistHomotopy_tmul,map_sub,map_neg,map_mul,signMap_signMap,
      signMap_gen,d1_head1,head_gen_mul,ite_true]
    have hd := (data1 R).sign_anticommutes a
    change d1 R (signMap R a)= -signMap R (d1 R a) at hd
    rw [hd]
    simp only [map_neg,TensorProduct.neg_tmul,TensorProduct.tmul_neg,
      TensorProduct.tmul_sub,TensorProduct.tmul_add,mul_neg,neg_mul,neg_neg]
    simp only [head_paper_gen_mul,ite_true]
    abel
  exact LinearMap.congr_fun he x

end
end MaoLuA1Diagonal
