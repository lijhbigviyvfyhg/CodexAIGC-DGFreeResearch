import MaoLuPicardTransport.IsoClassCategory
import Mathlib.Algebra.Group.Equiv.Opposite

namespace MaoLuPicardTransport
open CategoryTheory
open scoped Bicategory
noncomputable section
universe w v u
variable {B : Type u} [Bicategory.{w,v} B]

def picardMonoidEquiv {A C : B} (M : A ⟶ C) (N : C ⟶ A)
    (e : M ≫ N ≅ 𝟙 A) (f : N ≫ M ≅ 𝟙 C) :
    Skeleton (A ⟶ A) ≃* Skeleton (C ⟶ C) :=
  (endIsoClassMonoidEquiv A).trans
    ((MulEquiv.op (isoClassIso M N e f).conj).trans (endIsoClassMonoidEquiv C).symm)

def picardGroupEquiv {A C : B} (M : A ⟶ C) (N : C ⟶ A)
    (e : M ≫ N ≅ 𝟙 A) (f : N ≫ M ≅ 𝟙 C) :
    (Skeleton (A ⟶ A))ˣ ≃* (Skeleton (C ⟶ C))ˣ :=
  Units.mapEquiv (picardMonoidEquiv M N e f)

theorem picardMonoidEquiv_apply {A C : B} (M : A ⟶ C) (N : C ⟶ A)
    (e : M ≫ N ≅ 𝟙 A) (f : N ≫ M ≅ 𝟙 C) (x : Skeleton (A ⟶ A)) :
    picardMonoidEquiv M N e f x=toSkeleton (N ≫ (x.out ≫ M)) := by
  change toSkeleton ((toSkeleton N).out ≫
    (toSkeleton (x.out ≫ (toSkeleton M).out)).out)=_
  exact congr_toSkeleton_of_iso
    (Bicategory.whiskerRightIso (B := B) (preCounitIso N) _ ≪≫
      Bicategory.whiskerLeftIso (B := B) N (preCounitIso (x.out ≫ (toSkeleton M).out)) ≪≫
      Bicategory.whiskerLeftIso (B := B) N
        (Bicategory.whiskerLeftIso (B := B) x.out (preCounitIso M)))

theorem picardMonoidEquiv_toSkeleton {A C : B} (M : A ⟶ C) (N : C ⟶ A)
    (e : M ≫ N ≅ 𝟙 A) (f : N ≫ M ≅ 𝟙 C) (X : A ⟶ A) :
    picardMonoidEquiv M N e f (toSkeleton X)=toSkeleton (N ≫ (X ≫ M)) := by
  rw [picardMonoidEquiv_apply]
  exact congr_toSkeleton_of_iso
    (Bicategory.whiskerLeftIso (B := B) N
      (Bicategory.whiskerRightIso (B := B) (preCounitIso X) M))

theorem picardGroupEquiv_val {A C : B} (M : A ⟶ C) (N : C ⟶ A)
    (e : M ≫ N ≅ 𝟙 A) (f : N ≫ M ≅ 𝟙 C) (x : (Skeleton (A ⟶ A))ˣ) :
    (picardGroupEquiv M N e f x).val=picardMonoidEquiv M N e f x.val := rfl

def picardGroupEquivOfBicategoryEquivalence {A C : B} (e : Bicategory.Equivalence A C) :
    (Skeleton (A ⟶ A))ˣ ≃* (Skeleton (C ⟶ C))ˣ :=
  picardGroupEquiv e.hom e.inv e.unit.symm e.counit

end
end MaoLuPicardTransport
