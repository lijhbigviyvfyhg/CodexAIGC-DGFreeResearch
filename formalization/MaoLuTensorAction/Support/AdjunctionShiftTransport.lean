import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Adjunction.Unique

universe u₁ u₂ v₁ v₂ w
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

theorem adjunctionOfNatIsoRight_unit {F : C ⥤ D} {G G' : D ⥤ C}
    (adj : F ⊣ G) (e : G ≅ G') (X : C) :
    (adj.ofNatIsoRight e).unit.app X = adj.unit.app X ≫ e.hom.app (F.obj X) := by
  have h : (adj.ofNatIsoRight e).unit.app X =
      (adj.ofNatIsoRight e).homEquiv X (F.obj X) (𝟙 _) := by
    erw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h]
  dsimp only [Adjunction.ofNatIsoRight]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change adj.homEquiv X (F.obj X) (𝟙 _) ≫ e.hom.app (F.obj X) = _
  erw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id]

theorem adjunctionOfNatIsoLeft_unit {F F' : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (e : F ≅ F') (X : C) :
    (adj.ofNatIsoLeft e).unit.app X = adj.unit.app X ≫ G.map (e.hom.app X) := by
  have h : (adj.ofNatIsoLeft e).unit.app X =
      (adj.ofNatIsoLeft e).homEquiv X (F'.obj X) (𝟙 _) := by
    erw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h]
  dsimp only [Adjunction.ofNatIsoLeft]
  rw [Adjunction.mkOfHomEquiv_homEquiv]
  change adj.homEquiv X (F'.obj X) (e.hom.app X ≫ 𝟙 _) = _
  rw [Category.comp_id, Adjunction.homEquiv_unit]

variable {Γ : Type w} [AddMonoid Γ] [HasShift C Γ] [HasShift D Γ]

theorem adjunctionOfNatIsoRight_commShift {F : C ⥤ D} {G G' : D ⥤ C}
    (adj : F ⊣ G) (e : G ≅ G') [F.CommShift Γ] [G.CommShift Γ] [G'.CommShift Γ]
    [adj.CommShift Γ] [NatTrans.CommShift e.hom Γ] : (adj.ofNatIsoRight e).CommShift Γ := by
  apply Adjunction.CommShift.mk' (adj.ofNatIsoRight e) Γ
  have h : (adj.ofNatIsoRight e).unit = adj.unit ≫ Functor.whiskerLeft F e.hom := by
    ext X
    exact adjunctionOfNatIsoRight_unit adj e X
  rw [h]
  infer_instance

theorem adjunctionOfNatIsoLeft_commShift {F F' : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (e : F ≅ F') [F.CommShift Γ] [F'.CommShift Γ] [G.CommShift Γ]
    [adj.CommShift Γ] [NatTrans.CommShift e.hom Γ] : (adj.ofNatIsoLeft e).CommShift Γ := by
  apply Adjunction.CommShift.mk' (adj.ofNatIsoLeft e) Γ
  have h : (adj.ofNatIsoLeft e).unit = adj.unit ≫ Functor.whiskerRight e.hom G := by
    ext X
    exact adjunctionOfNatIsoLeft_unit adj e X
  rw [h]
  infer_instance

end DGAlgebra
