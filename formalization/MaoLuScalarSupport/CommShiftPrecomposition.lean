import Mathlib.CategoryTheory.Shift.Localization

open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C D E : Type*} [Category C] [Category D] [Category E]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W]
  {F G : D ⥤ E} (τ : F ⟶ G) (A : Type*) [AddMonoid A]
  [HasShift C A] [HasShift D A] [HasShift E A]
  [L.CommShift A] [F.CommShift A] [G.CommShift A]

include W in
theorem commShift_of_localization_precomposition
    [NatTrans.CommShift (Functor.whiskerLeft L τ) A] : NatTrans.CommShift τ A := by
  constructor
  intro a
  apply Localization.natTrans_ext L W
  intro X
  have h := NatTrans.shift_app_comm (Functor.whiskerLeft L τ) a X
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc] at h
  rw [← τ.naturality_assoc] at h
  exact (cancel_epi (F.map ((L.commShiftIso a).hom.app X))).1 h

end DGAlgebra
