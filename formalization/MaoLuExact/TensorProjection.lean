import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

namespace MaoLuExact
open CategoryTheory MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem tensorProjection_left {X : C} (η : 𝟙_ C ⟶ X) (ε : X ⟶ 𝟙_ C) (h : η ≫ ε=𝟙 _) :
    ((ρ_ X).inv ≫ X ◁ η) ≫ (X ◁ ε ≫ (ρ_ X).hom)=𝟙 X := by
  rw [Category.assoc,← whiskerLeft_comp_assoc,h,whiskerLeft_id,Category.id_comp,Iso.inv_hom_id]

theorem tensorProjection_right {X : C} (η : 𝟙_ C ⟶ X) (ε : X ⟶ 𝟙_ C) :
    ((λ_ X).inv ≫ η ▷ X) ≫ (X ◁ ε ≫ (ρ_ X).hom)=ε ≫ η := by
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc,rightUnitor_naturality]
  rw [← Category.assoc,← leftUnitor_inv_naturality]
  rw [Category.assoc,unitors_inv_equal,Iso.inv_hom_id_assoc]

end MaoLuExact
