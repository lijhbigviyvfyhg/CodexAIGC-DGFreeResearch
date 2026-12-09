import Mathlib.CategoryTheory.Shift.CommShift

open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C D E : Type*} [Category C] [Category D] [Category E]
  (L : C ⥤ D) {F G : D ⥤ E} (τ : F ⟶ G) (Γ : Type*) [AddMonoid Γ]
  [HasShift C Γ] [HasShift D Γ] [HasShift E Γ]
  [L.CommShift Γ] [F.CommShift Γ] [G.CommShift Γ]
  [((Functor.whiskeringLeft C D E).obj L).Faithful]

theorem commShift_of_faithful_precomposition
    [NatTrans.CommShift (Functor.whiskerLeft L τ) Γ] : NatTrans.CommShift τ Γ := by
  constructor
  intro a
  apply ((Functor.whiskeringLeft C D E).obj L).map_injective
  apply NatTrans.ext
  funext X
  have h := NatTrans.shift_app_comm (Functor.whiskerLeft L τ) a X
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc] at h
  rw [← τ.naturality_assoc] at h
  exact (cancel_epi (F.map ((L.commShiftIso a).hom.app X))).1 h

end DGAlgebra
