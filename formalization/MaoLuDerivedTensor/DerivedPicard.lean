import MaoLuDerivedTensor.DerivedTensor

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory DGAlgebra
noncomputable section
universe u v w

theorem skeleton_out_class {C : Type v} [Category.{w} C] (X : Skeleton C) : toSkeleton X.out=X :=
  toSkeleton_fromSkeleton_obj X

theorem isUnit_skeleton_iff {C : Type v} [Category.{w} C] [MonoidalCategory C] (P : C) :
    IsUnit (toSkeleton P) ↔ ∃ Q : C, Nonempty (P ⊗ Q ≅ 𝟙_ C) ∧ Nonempty (Q ⊗ P ≅ 𝟙_ C) := by
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨b,h₁,h₂⟩
    have hb : toSkeleton b.out=b := toSkeleton_fromSkeleton_obj b
    refine ⟨b.out,?_,?_⟩
    · apply toSkeleton_eq_toSkeleton_iff.mp
      rw [Skeleton.toSkeleton_tensorObj,hb]
      exact h₁
    · apply toSkeleton_eq_toSkeleton_iff.mp
      rw [Skeleton.toSkeleton_tensorObj,hb]
      exact h₂
  · rintro ⟨Q,h₁,h₂⟩
    refine ⟨toSkeleton Q,?_,?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj]
      exact toSkeleton_eq_toSkeleton_iff.mpr h₁
    · rw [← Skeleton.toSkeleton_tensorObj]
      exact toSkeleton_eq_toSkeleton_iff.mpr h₂

variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

/-- The group of invertible isomorphism classes in the actual DG bimodule derived category. -/
abbrev DPic := (Skeleton (MaoLuBimod.DerivedBimodule A A))ˣ

instance derivedPicardGroup : Group (DPic A) := inferInstanceAs (Group (_ˣ))

def IsTwoSidedTilting (P : MaoLuBimod.DerivedBimodule A A) : Prop :=
  ∃ Q : MaoLuBimod.DerivedBimodule A A,
    Nonempty (P ⊗ Q ≅ 𝟙_ (MaoLuBimod.DerivedBimodule A A)) ∧
    Nonempty (Q ⊗ P ≅ 𝟙_ (MaoLuBimod.DerivedBimodule A A))

theorem derivedPicard_iff_tilting (P : MaoLuBimod.DerivedBimodule A A) :
    IsUnit (toSkeleton P) ↔ IsTwoSidedTilting A P := isUnit_skeleton_iff P

def tiltingClass (P : MaoLuBimod.DerivedBimodule A A) (hP : IsTwoSidedTilting A P) : DPic A :=
  Classical.choose ((derivedPicard_iff_tilting A P).2 hP)

theorem tiltingClass_val (P : MaoLuBimod.DerivedBimodule A A) (hP : IsTwoSidedTilting A P) :
    ((tiltingClass A P hP : DPic A) : Skeleton (MaoLuBimod.DerivedBimodule A A))=toSkeleton P :=
  Classical.choose_spec ((derivedPicard_iff_tilting A P).2 hP)

theorem derivedPicard_unit_diagonal :
    ((1 : DPic A) : Skeleton (MaoLuBimod.DerivedBimodule A A))=
      toSkeleton ((MaoLuBimod.toDerivedBimodule A A).obj (Bimod.regular A)) := by
  change (1 : Skeleton (MaoLuBimod.DerivedBimodule A A))=_
  rw [Skeleton.one_eq]
  exact congr_toSkeleton_of_iso (derivedTensorUnitIso A)

theorem derivedPicard_mul_tensor (x y : DPic A) :
    ((x*y : DPic A) : Skeleton (MaoLuBimod.DerivedBimodule A A))=
      toSkeleton ((x : Skeleton (MaoLuBimod.DerivedBimodule A A)).out ⊗
        (y : Skeleton (MaoLuBimod.DerivedBimodule A A)).out) := by
  rw [Skeleton.toSkeleton_tensorObj,skeleton_out_class,skeleton_out_class]
  rfl

theorem derivedPicard_rep_tilting (x : DPic A) :
    IsTwoSidedTilting A (x : Skeleton (MaoLuBimod.DerivedBimodule A A)).out := by
  apply (derivedPicard_iff_tilting A _).1
  rw [skeleton_out_class]
  exact Units.isUnit x

end
end MaoLuDerivedTensor
