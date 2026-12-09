import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Whiskering
import Mathlib.Algebra.Ring.NegOnePow

namespace MaoLuKoszulPerfect
open CategoryTheory
noncomputable section

/-- Shift compatibility is detected by any faithful precomposition
functor; in particular by the actual homotopy quotient. -/
theorem commShift_of_faithful_precomp {C' C D : Type*}
    [Category C'] [Category C] [Category D]
    [HasShift C' ℤ] [HasShift C ℤ] [HasShift D ℤ]
    (K : C' ⥤ C) [K.CommShift ℤ]
    [((Functor.whiskeringLeft C' C D).obj K).Faithful]
    {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)
    [NatTrans.CommShift (Functor.whiskerLeft K τ) ℤ] : NatTrans.CommShift τ ℤ := by
  constructor
  intro n
  apply ((Functor.whiskeringLeft C' C D).obj K).map_injective
  apply NatTrans.ext
  funext X
  change (F.commShiftIso n).hom.app (K.obj X) ≫
      (CategoryTheory.shiftFunctor D n).map (τ.app (K.obj X)) =
    τ.app ((CategoryTheory.shiftFunctor C n).obj (K.obj X)) ≫ (G.commShiftIso n).hom.app (K.obj X)
  apply (cancel_epi (F.map ((K.commShiftIso n).hom.app X))).1
  have he := NatTrans.shift_app_comm (Functor.whiskerLeft K τ) n X
  simp only [Functor.commShiftIso_comp_hom_app,Functor.whiskerLeft_app,Functor.comp_map] at he
  simp only [Category.assoc] at he ⊢
  rw [← τ.naturality_assoc] at he
  exact he

end
end MaoLuKoszulPerfect
