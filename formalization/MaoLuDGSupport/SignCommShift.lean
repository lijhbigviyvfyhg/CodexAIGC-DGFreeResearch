import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Algebra.Ring.NegOnePow

/-! Twisting a coherent shift comparison by the character n ↦ (-1)^n. -/

open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C D : Type*} [Category C] [Category D] [Preadditive D]

def signIso (n : ℤ) {X Y : D} (e : X ≅ Y) : X ≅ Y where
  hom := n.negOnePow • e.hom
  inv := n.negOnePow • e.inv
  hom_inv_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
      one_smul, e.hom_inv_id]
  inv_hom_id := by
    rw [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, Int.units_mul_self,
      one_smul, e.inv_hom_id]

variable [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  (F : C ⥤ D) [F.CommShift ℤ]

def signTwistCommShift : F.CommShift ℤ where
  iso n := signIso n (F.commShiftIso n)
  zero := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    dsimp only [signIso]
    rw [NatTrans.app_units_zsmul, Int.negOnePow_zero, one_smul, F.commShiftIso_zero]
  add a b := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    rw [Functor.CommShift.isoAdd_hom_app]
    simp only [signIso, NatTrans.app_units_zsmul]
    rw [F.commShiftIso_add, Functor.CommShift.isoAdd_hom_app]
    rw [Functor.map_units_smul]
    simp only [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
    rw [Int.negOnePow_add, mul_comm a.negOnePow b.negOnePow]

end DGAlgebra
