import DGAlgebra.ModuleShiftStructure
import Mathlib.CategoryTheory.Shift.CommShift

/-! The underlying-complex functor commutes coherently with integer shifts. -/

universe u

open CategoryTheory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance forgetModule_commShift : (forgetModule A).CommShift ℤ where
  iso n := moduleShiftForgetIso n
  zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    change 𝟙 _ = (moduleShiftZeroIso M).hom.hom ≫
      (shiftFunctorZero (Complex.{u, u} R) ℤ).inv.app M.X
    rw [moduleShiftZeroIso_hom_hom, Iso.hom_inv_id_app]
    rfl
  add a b := by
    apply Iso.ext
    apply NatTrans.ext
    funext M
    change 𝟙 _ = (moduleShiftAddIso M a b).hom.hom ≫ 𝟙 _ ≫
      (CategoryTheory.shiftFunctor (Complex.{u, u} R) b).map (𝟙 _) ≫
        (shiftFunctorAdd (Complex.{u, u} R) a b).inv.app M.X
    rw [moduleShiftAddIso_hom_hom, CategoryTheory.Functor.map_id]
    change 𝟙 (M.X⟦a + b⟧) = (shiftFunctorAdd (Complex.{u, u} R) a b).hom.app M.X ≫
      𝟙 (M.X⟦a⟧⟦b⟧) ≫ (shiftFunctorAdd (Complex.{u, u} R) a b).inv.app M.X
    simp

@[simp]
theorem forgetModule_commShiftIso_hom_app (n : ℤ) (M : LeftModule A) :
    ((forgetModule A).commShiftIso n).hom.app M = 𝟙 (M.X⟦n⟧) := rfl

@[simp]
theorem forgetModule_commShiftIso_inv_app (n : ℤ) (M : LeftModule A) :
    ((forgetModule A).commShiftIso n).inv.app M = 𝟙 (M.X⟦n⟧) := rfl

@[simp]
theorem forgetModule_map_shift {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    (forgetModule A).map (f⟦n⟧') = ((forgetModule A).map f)⟦n⟧' :=
  moduleShiftFunctor_map_hom f n

@[simp]
theorem forgetModule_map_shiftComm (M : LeftModule A) (a b : ℤ) :
    (forgetModule A).map ((shiftFunctorComm (LeftModule A) a b).hom.app M) =
      (shiftFunctorComm (Complex.{u, u} R) a b).hom.app M.X := by
  rw [Functor.map_shiftFunctorComm_hom_app]
  simp
  change 𝟙 (M.X⟦a⟧⟦b⟧) ≫
    (CategoryTheory.shiftFunctor (Complex.{u, u} R) b).map (𝟙 (M.X⟦a⟧)) ≫
      (shiftFunctorComm (Complex.{u, u} R) a b).hom.app M.X = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]

def moduleShiftStrictMap {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    shiftModule M n ⟶ shiftModule N n := by
  letI : Mod_Class A.X (M.X⟦n⟧) := (shiftModule M n).mod
  letI : Mod_Class A.X (N.X⟦n⟧) := (shiftModule N n).mod
  have h := IsMod_Hom.smul_hom (A := A.X) (f := ((moduleShiftFunctor (A := A) n).map f).hom)
  rw [moduleShiftFunctor_map_hom] at h
  exact Mod_.Hom.mk' (f.hom⟦n⟧') h

theorem moduleShiftStrictMap_eq {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    moduleShiftStrictMap A f n = f⟦n⟧' := by
  apply Mod_.hom_ext
  exact (moduleShiftFunctor_map_hom f n).symm

end DGAlgebra
