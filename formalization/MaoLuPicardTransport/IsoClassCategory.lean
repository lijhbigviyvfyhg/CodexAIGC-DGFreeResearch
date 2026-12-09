import MaoLuCoherence
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

namespace MaoLuPicardTransport
open CategoryTheory
open scoped Bicategory
noncomputable section
universe w v u

structure IsoClassObject (B : Type u) where
  obj : B

variable {B : Type u} [Bicategory.{w,v} B]

instance isoClassCategory : Category (IsoClassObject B) where
  Hom A C := Skeleton (A.obj ⟶ C.obj)
  id A := toSkeleton (𝟙 A.obj)
  comp M N := toSkeleton (M.out ≫ N.out)
  id_comp {A C} M := by
    change toSkeleton ((toSkeleton (𝟙 A.obj)).out ≫ M.out)=M
    exact (congr_toSkeleton_of_iso
      (Bicategory.whiskerRightIso (B := B) (preCounitIso (𝟙 A.obj)) M.out ≪≫
        Bicategory.leftUnitor (B := B) M.out)).trans (Quotient.out_eq M)
  comp_id {A C} M := by
    change toSkeleton (M.out ≫ (toSkeleton (𝟙 C.obj)).out)=M
    exact (congr_toSkeleton_of_iso
      (Bicategory.whiskerLeftIso (B := B) M.out (preCounitIso (𝟙 C.obj)) ≪≫
        Bicategory.rightUnitor (B := B) M.out)).trans (Quotient.out_eq M)
  assoc {A C D E} M N P := by
    change toSkeleton ((toSkeleton (M.out ≫ N.out)).out ≫ P.out)=
      toSkeleton (M.out ≫ (toSkeleton (N.out ≫ P.out)).out)
    exact congr_toSkeleton_of_iso
      (Bicategory.whiskerRightIso (B := B) (preCounitIso (M.out ≫ N.out)) P.out ≪≫
        Bicategory.associator (B := B) M.out N.out P.out ≪≫
        Bicategory.whiskerLeftIso (B := B) M.out (preCounitIso (N.out ≫ P.out)).symm)

def endIsoClassMonoidEquiv (A : B) :
    Skeleton (A ⟶ A) ≃* (CategoryTheory.End (⟨A⟩ : IsoClassObject B))ᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem isoClass_comp {A C D : B} (M : A ⟶ C) (N : C ⟶ D) :
    toSkeleton ((toSkeleton M).out ≫ (toSkeleton N).out)=toSkeleton (M ≫ N) :=
  congr_toSkeleton_of_iso
    (Bicategory.whiskerRightIso (B := B) (preCounitIso M) (toSkeleton N).out ≪≫
      Bicategory.whiskerLeftIso (B := B) M (preCounitIso N))

def isoClassIso {A C : B} (M : A ⟶ C) (N : C ⟶ A)
    (e : M ≫ N ≅ 𝟙 A) (f : N ≫ M ≅ 𝟙 C) :
    (⟨A⟩ : IsoClassObject B) ≅ ⟨C⟩ where
  hom := toSkeleton M
  inv := toSkeleton N
  hom_inv_id := (isoClass_comp M N).trans (congr_toSkeleton_of_iso e)
  inv_hom_id := (isoClass_comp N M).trans (congr_toSkeleton_of_iso f)

end
end MaoLuPicardTransport
