import MaoLuKoszulCoalgebras.DualTruncatedData

namespace MaoLuKoszulCoalgebras
open Module MaoLuExt MaoLuInvariants
open scoped TensorProduct
noncomputable section
variable (k : Type) [Field k]

/-- The comultiplication is the ACTUAL transpose of multiplication of the
actual truncated Ext algebra, under the native finite dual tensor pairing. -/
theorem dualTruncatedComul_transpose_multiplication (n : ℕ) :
    (TensorProduct.dualDistrib k (Truncated k n) (Truncated k n)).comp (dualTruncatedComul k n)=
      (LinearMap.mul' k (Truncated k n)).dualMap := by
  apply (dualTruncatedBasis k n).ext
  intro r
  apply TensorProduct.ext'
  intro a b
  change TensorProduct.dualDistrib k (Truncated k n) (Truncated k n)
    (dualTruncatedComul k n (dualTruncatedBasis k n r)) (a⊗ₜ[k]b)=
      (dualTruncatedBasis k n r) (a*b)
  rw [dualTruncatedComul_basis]
  simpa [map_sum,Finset.sum_apply,apply_ite,ite_apply,dualTruncatedBasis_eq_coord,
    TensorProduct.dualDistrib_apply,mul_ite] using (coord_mul (R := k) r a b).symm

end
end MaoLuKoszulCoalgebras
