import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Adjunction.Unique

universe u₁ u₂ v₁ v₂ w
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  {Γ : Type w} [AddMonoid Γ] [HasShift C Γ] [HasShift D Γ]

theorem adjunctionRightAdjointUniq_commShift {F : C ⥤ D} {G G' : D ⥤ C}
    (a : F ⊣ G) (b : F ⊣ G') [F.CommShift Γ] [G.CommShift Γ] [G'.CommShift Γ]
    [a.CommShift Γ] [b.CommShift Γ] : NatTrans.CommShift (a.rightAdjointUniq b).hom Γ := by
  have h : (a.rightAdjointUniq b).hom =
      G.rightUnitor.inv ≫ Functor.whiskerLeft G b.unit ≫ (Functor.associator G F G').inv ≫
        Functor.whiskerRight a.counit G' ≫ G'.leftUnitor.hom := by
    ext X
    simp [Adjunction.rightAdjointUniq, conjugateIsoEquiv_apply_hom, conjugateEquiv_apply_app]
  rw [h]
  infer_instance

theorem adjunctionLeftAdjointUniq_commShift {F F' : C ⥤ D} {G : D ⥤ C}
    (a : F ⊣ G) (b : F' ⊣ G) [F.CommShift Γ] [F'.CommShift Γ] [G.CommShift Γ]
    [a.CommShift Γ] [b.CommShift Γ] : NatTrans.CommShift (a.leftAdjointUniq b).hom Γ := by
  have h : (a.leftAdjointUniq b).hom =
      F.leftUnitor.inv ≫ Functor.whiskerRight b.unit F ≫ (Functor.associator F' G F).hom ≫
        Functor.whiskerLeft F' a.counit ≫ F'.rightUnitor.hom := by
    ext X
    simp [Adjunction.leftAdjointUniq, conjugateIsoEquiv_symm_apply_inv, conjugateEquiv_symm_apply_app]
  rw [h]
  infer_instance

end DGAlgebra
