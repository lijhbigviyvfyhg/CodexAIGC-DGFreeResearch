import MaoLuKoszulCoalgebras.TensorCoordinates

namespace MaoLuKoszulCoalgebras
open Module
noncomputable section
variable (k : Type) [Field k]

theorem dualTruncatedCounit_repr (n : ℕ) [NeZero n] (c : DualTruncated k n) :
    dualTruncatedCounit k n c=(dualTruncatedBasis k n).repr c 0 := by
  have he : dualTruncatedCounit k n=
      (LinearMap.proj (0 : Fin n)).comp (dualTruncatedBasis k n).equivFun.toLinearMap := by
    apply (dualTruncatedBasis k n).ext
    intro j
    rw [dualTruncatedCounit_basis]
    change (if j.val=0 then 1 else 0)=
      (dualTruncatedBasis k n).repr (dualTruncatedBasis k n j) 0
    rw [Basis.repr_self]
    simp only [Finsupp.single_apply,Fin.ext_iff,Fin.val_zero]
  exact LinearMap.congr_fun he c

end
end MaoLuKoszulCoalgebras
