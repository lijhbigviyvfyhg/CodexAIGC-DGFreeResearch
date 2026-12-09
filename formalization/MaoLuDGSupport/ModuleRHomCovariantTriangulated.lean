import MaoLuDGSupport.ModuleHomCovariantTriangulated
import MaoLuDGSupport.ModuleRHomDerivedUniversal
import Mathlib.CategoryTheory.Localization.Triangulated

/-! Derived Hom preserves distinguished triangles in its covariant variable. -/

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

instance projectiveRHomFirst_obj_commShift (X : (HomotopyDerived A)ᵒᵖ) :
    ((projectiveRHomFirst A).obj X).CommShift ℤ :=
  inferInstanceAs ((moduleHomHomotopyCovariant
    (((projectiveDerivedSection A).obj X.unop).as) ⋙ DerivedCategory.Qh).CommShift ℤ)

instance projectiveRHomFirst_obj_isTriangulated (X : (HomotopyDerived A)ᵒᵖ) :
    ((projectiveRHomFirst A).obj X).IsTriangulated :=
  inferInstanceAs ((moduleHomHomotopyCovariant
    (((projectiveDerivedSection A).obj X.unop).as) ⋙ DerivedCategory.Qh).IsTriangulated)

def RHomBookObjectLifting (X : (HomotopyDerived A)ᵒᵖ) :
    Localization.Lifting (homotopyToDerived A) (homotopyQuasiIsomorphisms A)
      ((projectiveRHomFirst A).obj X) ((RHomBook A).obj X) :=
  ⟨(RHomBookFactors A).app X⟩

instance RHomBook_obj_commShift (X : (HomotopyDerived A)ᵒᵖ) :
    ((RHomBook A).obj X).CommShift ℤ := by
  letI := RHomBookObjectLifting A X
  exact Functor.commShiftOfLocalization (homotopyToDerived A) (homotopyQuasiIsomorphisms A) ℤ
    ((projectiveRHomFirst A).obj X) ((RHomBook A).obj X)

instance RHomBookFactors_obj_commShift (X : (HomotopyDerived A)ᵒᵖ) :
    NatTrans.CommShift
      (show homotopyToDerived A ⋙ (RHomBook A).obj X ⟶ (projectiveRHomFirst A).obj X from
        ((RHomBookFactors A).app X).hom) ℤ := by
  letI := RHomBookObjectLifting A X
  exact NatTrans.commShift_iso_hom_of_localization (homotopyToDerived A)
    (homotopyQuasiIsomorphisms A) ℤ ((projectiveRHomFirst A).obj X) ((RHomBook A).obj X)

instance RHomBook_obj_isTriangulated (X : (HomotopyDerived A)ᵒᵖ) :
    ((RHomBook A).obj X).IsTriangulated :=
  Functor.isTriangulated_of_precomp_iso (F := homotopyToDerived A)
    (G := (RHomBook A).obj X) ((RHomBookFactors A).app X)

end DGAlgebra
