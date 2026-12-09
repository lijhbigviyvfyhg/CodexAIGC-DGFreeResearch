import MaoLuKoszulCoalgebras.DualTruncatedData
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace MaoLuKoszulCoalgebras
open Module MaoLuExt
open scoped TensorProduct
noncomputable section
variable (k : Type) [Field k]

def tensorBasisCoefficients (n : ℕ) (M : Type) [AddCommGroup M] [Module k M] :
    M⊗[k]DualTruncated k n≃ₗ[k](Fin n→M) :=
  TensorProduct.equivFinsuppOfBasisRight (dualTruncatedBasis k n) ≪≫ₗ
    Finsupp.linearEquivFunOnFinite k M (Fin n)

@[simp] theorem tensorBasisCoefficients_neg (n : ℕ) {M : Type} [AddCommGroup M] [Module k M]
    (x : M⊗[k]DualTruncated k n) :
    tensorBasisCoefficients k n M (-x)= -(tensorBasisCoefficients k n M x) :=
  _root_.map_neg (tensorBasisCoefficients k n M) x

@[simp] theorem tensorBasisCoefficients_sub (n : ℕ) {M : Type} [AddCommGroup M] [Module k M]
    (x y : M⊗[k]DualTruncated k n) :
    tensorBasisCoefficients k n M (x-y)=
      tensorBasisCoefficients k n M x-tensorBasisCoefficients k n M y :=
  _root_.map_sub (tensorBasisCoefficients k n M) x y

@[simp] theorem tensorBasisCoefficients_units (n : ℕ) {M : Type} [AddCommGroup M] [Module k M]
    (s : ℤˣ) (x : M⊗[k]DualTruncated k n) :
    tensorBasisCoefficients k n M (s • x)=s • tensorBasisCoefficients k n M x :=
  map_zsmul_unit (tensorBasisCoefficients k n M) s x

theorem tensorBasisCoefficients_tmul (n : ℕ) {M : Type} [AddCommGroup M] [Module k M]
    (a : M) (c : DualTruncated k n) (i : Fin n) :
    tensorBasisCoefficients k n M (a⊗ₜ[k]c) i=(dualTruncatedBasis k n).repr c i • a :=
  TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply _ _ _ _

theorem tensorBasisCoefficients_basis (n : ℕ) {M : Type} [AddCommGroup M] [Module k M]
    (a : M) (j : Fin n) :
    tensorBasisCoefficients k n M (a⊗ₜ[k]dualTruncatedBasis k n j)=Pi.single j a := by
  funext i
  rw [tensorBasisCoefficients_tmul,Basis.repr_self]
  by_cases h : i=j
  · subst i
    simp
  · simp [Finsupp.single_apply,h,Ne.symm h,Pi.single_apply]

def vectorPieceCoordinates (n : ℕ) (q : ℤ) :
    zVectorPiece k n q≃ₗ[k](Fin n→zAlgPiece k q) where
  toFun v i := ⟨v.val i,v.property i⟩
  invFun v := ⟨fun i => (v i).val,fun i => (v i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vectorTensorCoordinates (n : ℕ) (q : ℤ) :
    zVectorPiece k n q≃ₗ[k]zAlgPiece k q⊗[k]DualTruncated k n :=
  vectorPieceCoordinates k n q ≪≫ₗ (tensorBasisCoefficients k n (zAlgPiece k q)).symm

theorem vectorTensorCoordinates_symm_basis (n : ℕ) (q : ℤ)
    (a : zAlgPiece k q) (j : Fin n) :
    (vectorTensorCoordinates k n q).symm (a⊗ₜ[k]dualTruncatedBasis k n j)=
      (vectorPieceCoordinates k n q).symm (Pi.single j a) := by
  change (vectorPieceCoordinates k n q).symm
    (tensorBasisCoefficients k n (zAlgPiece k q) (a⊗ₜ[k]dualTruncatedBasis k n j))=_
  rw [tensorBasisCoefficients_basis]

end
end MaoLuKoszulCoalgebras
