import MaoLuEnvelope.EndBimoduleModels
import Mathlib.Algebra.Group.Units.Equiv

namespace MaoLuEnvelope
open CategoryTheory MonoidalCategory
noncomputable section
universe u₁ u₂ v₁ v₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

def skeletonMonoidHom (F : C ⥤ D) [F.Monoidal] : Skeleton C →* Skeleton D where
  toFun := F.mapSkeleton.obj
  map_one' := by
    rw [Skeleton.one_eq,F.mapSkeleton_obj_toSkeleton,Skeleton.one_eq]
    exact congr_toSkeleton_of_iso (Functor.Monoidal.εIso F).symm
  map_mul' X Y := by
    rw [Skeleton.mul_eq,F.mapSkeleton_obj_toSkeleton]
    change toSkeleton (F.obj (X.out ⊗ Y.out))=
      toSkeleton (F.obj X.out)*toSkeleton (F.obj Y.out)
    rw [← Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso (Functor.Monoidal.μIso F X.out Y.out).symm

theorem skeletonMonoidHom_class (F : C ⥤ D) [F.Monoidal] (X : C) :
    skeletonMonoidHom F (toSkeleton X)=toSkeleton (F.obj X) :=
  F.mapSkeleton_obj_toSkeleton X

def skeletonMonoidEquiv (E : C ≌ D) [E.functor.Monoidal] : Skeleton C ≃* Skeleton D :=
  MulEquiv.ofBijective (skeletonMonoidHom E.functor)
    ⟨E.functor.mapSkeleton_injective,E.functor.mapSkeleton_surjective⟩

def picardGroupEquiv (E : C ≌ D) [E.functor.Monoidal] :
    (Skeleton C)ˣ ≃* (Skeleton D)ˣ := Units.mapEquiv (skeletonMonoidEquiv E)

variable {k : Type u₁} [Field k] (A B : DGAlgebra.Algebra k)

def DPicEquivOfMonoidal
    (E : MaoLuBimod.DerivedBimodule A A ≌ MaoLuBimod.DerivedBimodule B B) [E.functor.Monoidal] :
    MaoLuDerivedTensor.DPic A ≃* MaoLuDerivedTensor.DPic B :=
  picardGroupEquiv E

theorem DPicEquivOfMonoidal_val
    (E : MaoLuBimod.DerivedBimodule A A ≌ MaoLuBimod.DerivedBimodule B B) [E.functor.Monoidal]
    (x : MaoLuDerivedTensor.DPic A) :
    ((DPicEquivOfMonoidal A B E x : MaoLuDerivedTensor.DPic B) :
        Skeleton (MaoLuBimod.DerivedBimodule B B))=
      E.functor.mapSkeleton.obj (x : Skeleton (MaoLuBimod.DerivedBimodule A A)) := rfl

end
end MaoLuEnvelope
