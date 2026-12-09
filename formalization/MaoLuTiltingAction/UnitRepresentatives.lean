import MaoLuTiltingAction.ModuleTensorEquivalence

namespace MaoLuTiltingAction
open CategoryTheory MonoidalCategory
noncomputable section
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def unitRightInverseIso (x : (Skeleton C)ˣ) : x.val.out ⊗ x.inv.out ≅ 𝟙_ C := by
  apply Nonempty.some
  apply toSkeleton_eq_toSkeleton_iff.mp
  calc
    toSkeleton (x.val.out ⊗ x.inv.out)=toSkeleton x.val.out*toSkeleton x.inv.out := Skeleton.toSkeleton_tensorObj _ _
    _=x.val*x.inv := congrArg₂ (·*·) (Quotient.out_eq x.val) (Quotient.out_eq x.inv)
    _=1 := x.val_inv
    _=toSkeleton (𝟙_ C) := Skeleton.one_eq

def unitLeftInverseIso (x : (Skeleton C)ˣ) : x.inv.out ⊗ x.val.out ≅ 𝟙_ C := by
  apply Nonempty.some
  apply toSkeleton_eq_toSkeleton_iff.mp
  calc
    toSkeleton (x.inv.out ⊗ x.val.out)=toSkeleton x.inv.out*toSkeleton x.val.out := Skeleton.toSkeleton_tensorObj _ _
    _=x.inv*x.val := congrArg₂ (·*·) (Quotient.out_eq x.inv) (Quotient.out_eq x.val)
    _=1 := x.inv_val
    _=toSkeleton (𝟙_ C) := Skeleton.one_eq

end
end MaoLuTiltingAction
