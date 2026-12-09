import MaoLuKoszulCoalgebras.DualTruncatedData
import MaoLuKoszulCoalgebras.GenericCoalgebraLaws

namespace MaoLuKoszulCoalgebras
open Module
open scoped TensorProduct
noncomputable section
variable (k : Type) [Field k]

theorem comul3_coassoc :
    TensorProduct.assoc k (DualTruncated k 3) (DualTruncated k 3) (DualTruncated k 3) ∘ₗ
      (dualTruncatedComul k 3).rTensor (DualTruncated k 3) ∘ₗ dualTruncatedComul k 3=
      (dualTruncatedComul k 3).lTensor (DualTruncated k 3) ∘ₗ dualTruncatedComul k 3 := by
  exact coassoc_of_basis3 (dualTruncatedBasis k 3) (dualTruncatedComul k 3)
    (comul3_zero k) (comul3_one k) (comul3_two k)

theorem comul3_left_counit :
    (dualTruncatedCounit k 3).rTensor (DualTruncated k 3) ∘ₗ dualTruncatedComul k 3=
      TensorProduct.mk k k (DualTruncated k 3) 1 := by
  apply (dualTruncatedBasis k 3).ext
  intro i
  fin_cases i <;>
    simp [LinearMap.comp_apply,comul3_zero,comul3_one,comul3_two,LinearMap.rTensor_tmul,dualTruncatedCounit_basis]

theorem comul3_right_counit :
    (dualTruncatedCounit k 3).lTensor (DualTruncated k 3) ∘ₗ dualTruncatedComul k 3=
      (TensorProduct.mk k (DualTruncated k 3) k).flip 1 := by
  apply (dualTruncatedBasis k 3).ext
  intro i
  fin_cases i <;>
    simp [LinearMap.comp_apply,comul3_zero,comul3_one,comul3_two,LinearMap.lTensor_tmul,dualTruncatedCounit_basis]

instance dualTruncatedCoalgebra3 : Coalgebra k (DualTruncated k 3) where
  toCoalgebraStruct := dualTruncatedCoalgebraStruct k 3
  coassoc := comul3_coassoc k
  rTensor_counit_comp_comul := comul3_left_counit k
  lTensor_counit_comp_comul := comul3_right_counit k

theorem comul4_coassoc :
    TensorProduct.assoc k (DualTruncated k 4) (DualTruncated k 4) (DualTruncated k 4) ∘ₗ
      (dualTruncatedComul k 4).rTensor (DualTruncated k 4) ∘ₗ dualTruncatedComul k 4=
      (dualTruncatedComul k 4).lTensor (DualTruncated k 4) ∘ₗ dualTruncatedComul k 4 := by
  exact coassoc_of_basis4 (dualTruncatedBasis k 4) (dualTruncatedComul k 4)
    (comul4_zero k) (comul4_one k) (comul4_two k) (comul4_three k)

theorem comul4_left_counit :
    (dualTruncatedCounit k 4).rTensor (DualTruncated k 4) ∘ₗ dualTruncatedComul k 4=
      TensorProduct.mk k k (DualTruncated k 4) 1 := by
  apply (dualTruncatedBasis k 4).ext
  intro i
  fin_cases i <;>
    simp [LinearMap.comp_apply,comul4_zero,comul4_one,comul4_two,comul4_three,LinearMap.rTensor_tmul,dualTruncatedCounit_basis]

theorem comul4_right_counit :
    (dualTruncatedCounit k 4).lTensor (DualTruncated k 4) ∘ₗ dualTruncatedComul k 4=
      (TensorProduct.mk k (DualTruncated k 4) k).flip 1 := by
  apply (dualTruncatedBasis k 4).ext
  intro i
  fin_cases i <;>
    simp [LinearMap.comp_apply,comul4_zero,comul4_one,comul4_two,comul4_three,LinearMap.lTensor_tmul,dualTruncatedCounit_basis]

instance dualTruncatedCoalgebra4 : Coalgebra k (DualTruncated k 4) where
  toCoalgebraStruct := dualTruncatedCoalgebraStruct k 4
  coassoc := comul4_coassoc k
  rTensor_counit_comp_comul := comul4_left_counit k
  lTensor_counit_comp_comul := comul4_right_counit k

@[simp] theorem coalgebra_comul3 :
    (Coalgebra.comul : DualTruncated k 3→ₗ[k]DualTruncated k 3⊗[k]DualTruncated k 3)=
      dualTruncatedComul k 3 := rfl

@[simp] theorem coalgebra_comul4 :
    (Coalgebra.comul : DualTruncated k 4→ₗ[k]DualTruncated k 4⊗[k]DualTruncated k 4)=
      dualTruncatedComul k 4 := rfl

@[simp] theorem coalgebra_counit3 :
    (Coalgebra.counit : DualTruncated k 3→ₗ[k]k)=dualTruncatedCounit k 3 := rfl

@[simp] theorem coalgebra_counit4 :
    (Coalgebra.counit : DualTruncated k 4→ₗ[k]k)=dualTruncatedCounit k 4 := rfl

end
end MaoLuKoszulCoalgebras
