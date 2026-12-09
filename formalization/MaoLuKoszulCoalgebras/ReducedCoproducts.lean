import MaoLuKoszulCoalgebras.Coaugmentation

namespace MaoLuKoszulCoalgebras
open Module
open scoped TensorProduct
noncomputable section
variable (k : Type) [Field k]

def dualReducedProjection (n : ℕ) [NeZero n] : DualTruncated k n→ₗ[k]DualTruncated k n :=
  LinearMap.id-(dualTruncatedCoaugmentationLinear k n).comp (dualTruncatedCounit k n)

theorem dualReducedProjection_basis (n : ℕ) [NeZero n] (r : Fin n) :
    dualReducedProjection k n (dualTruncatedBasis k n r)=
      if r.val=0 then 0 else dualTruncatedBasis k n r := by
  simp only [dualReducedProjection,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,dualTruncatedCounit_basis,dualTruncatedCoaugmentationLinear,
    coaugmentationLinear_apply]
  split_ifs with h
  · have hr : r=0 := Fin.ext h
    subst r
    simp
  · simp

def dualReducedComul (n : ℕ) [NeZero n] : DualTruncated k n→ₗ[k]
    DualTruncated k n⊗[k]DualTruncated k n :=
  (TensorProduct.map (dualReducedProjection k n) (dualReducedProjection k n)).comp
    (dualTruncatedComul k n)

theorem reduced3_zero : dualReducedComul k 3 (dualTruncatedBasis k 3 0)=0 := by
  simp [dualReducedComul,comul3_zero,dualReducedProjection_basis]

theorem reduced3_one : dualReducedComul k 3 (dualTruncatedBasis k 3 1)=0 := by
  simp [dualReducedComul,comul3_one,dualReducedProjection_basis]

theorem reduced3_two : dualReducedComul k 3 (dualTruncatedBasis k 3 2)=
    dualTruncatedBasis k 3 1⊗ₜ[k]dualTruncatedBasis k 3 1 := by
  simp [dualReducedComul,comul3_two,dualReducedProjection_basis]

theorem reduced4_zero : dualReducedComul k 4 (dualTruncatedBasis k 4 0)=0 := by
  simp [dualReducedComul,comul4_zero,dualReducedProjection_basis]

theorem reduced4_one : dualReducedComul k 4 (dualTruncatedBasis k 4 1)=0 := by
  simp [dualReducedComul,comul4_one,dualReducedProjection_basis]

theorem reduced4_two : dualReducedComul k 4 (dualTruncatedBasis k 4 2)=
    dualTruncatedBasis k 4 1⊗ₜ[k]dualTruncatedBasis k 4 1 := by
  simp [dualReducedComul,comul4_two,dualReducedProjection_basis]

theorem reduced4_three : dualReducedComul k 4 (dualTruncatedBasis k 4 3)=
    dualTruncatedBasis k 4 1⊗ₜ[k]dualTruncatedBasis k 4 2+
      dualTruncatedBasis k 4 2⊗ₜ[k]dualTruncatedBasis k 4 1 := by
  simp [dualReducedComul,comul4_three,dualReducedProjection_basis]

theorem reduced3_nilpotent :
    (dualReducedComul k 3).rTensor (DualTruncated k 3) ∘ₗ dualReducedComul k 3=0 := by
  apply (dualTruncatedBasis k 3).ext
  intro i
  fin_cases i <;>
    simp [LinearMap.comp_apply,reduced3_zero,reduced3_one,reduced3_two,
      LinearMap.rTensor_tmul]

theorem reduced4_nilpotent :
    ((dualReducedComul k 4).rTensor (DualTruncated k 4)).rTensor (DualTruncated k 4) ∘ₗ
      (dualReducedComul k 4).rTensor (DualTruncated k 4) ∘ₗ dualReducedComul k 4=0 := by
  apply (dualTruncatedBasis k 4).ext
  intro i
  fin_cases i <;>
    simp [LinearMap.comp_apply,reduced4_zero,reduced4_one,reduced4_two,reduced4_three,
      LinearMap.rTensor_tmul,TensorProduct.add_tmul]

end
end MaoLuKoszulCoalgebras
