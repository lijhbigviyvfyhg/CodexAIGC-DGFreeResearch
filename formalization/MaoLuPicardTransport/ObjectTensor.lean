import MaoLuPicardTransport.Conjugation

namespace MaoLuPicardTransport
open CategoryTheory MonoidalCategory
noncomputable section
universe u₁ u₂ v₁ v₂
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

def skeletonObjectMonoidHom (F : C ⥤ D) (ε : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (μ : ∀ X Y, F.obj (X ⊗ Y) ≅ F.obj X ⊗ F.obj Y) : Skeleton C →* Skeleton D where
  toFun := F.mapSkeleton.obj
  map_one' := by
    rw [Skeleton.one_eq,F.mapSkeleton_obj_toSkeleton,Skeleton.one_eq]
    exact congr_toSkeleton_of_iso ε
  map_mul' X Y := by
    rw [Skeleton.mul_eq,F.mapSkeleton_obj_toSkeleton]
    change toSkeleton (F.obj (X.out ⊗ Y.out))=toSkeleton (F.obj X.out)*toSkeleton (F.obj Y.out)
    rw [←Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso (μ X.out Y.out)

def skeletonObjectMonoidEquiv (E : C ≌ D) (ε : E.functor.obj (𝟙_ C) ≅ 𝟙_ D)
    (μ : ∀ X Y, E.functor.obj (X ⊗ Y) ≅ E.functor.obj X ⊗ E.functor.obj Y) :
    Skeleton C ≃* Skeleton D :=
  MulEquiv.ofBijective (skeletonObjectMonoidHom E.functor ε μ)
    ⟨E.functor.mapSkeleton_injective,E.functor.mapSkeleton_surjective⟩

theorem skeletonObjectMonoidEquiv_class (E : C ≌ D) (ε : E.functor.obj (𝟙_ C) ≅ 𝟙_ D)
    (μ : ∀ X Y, E.functor.obj (X ⊗ Y) ≅ E.functor.obj X ⊗ E.functor.obj Y) (X : C) :
    skeletonObjectMonoidEquiv E ε μ (toSkeleton X)=toSkeleton (E.functor.obj X) :=
  E.functor.mapSkeleton_obj_toSkeleton X

variable {E : Type*} [Category E]

theorem skeletonMap_comp (F : C ⥤ D) (G : D ⥤ E) (X : Skeleton C) :
    G.mapSkeleton.obj (F.mapSkeleton.obj X)=toSkeleton (G.obj (F.obj X.out)) := by
  calc
    _=G.mapSkeleton.obj (F.mapSkeleton.obj (toSkeleton X.out)) :=
      congrArg (fun Y => G.mapSkeleton.obj (F.mapSkeleton.obj Y)) (Quotient.out_eq X).symm
    _=_ := by rw [F.mapSkeleton_obj_toSkeleton,G.mapSkeleton_obj_toSkeleton]

end
end MaoLuPicardTransport
