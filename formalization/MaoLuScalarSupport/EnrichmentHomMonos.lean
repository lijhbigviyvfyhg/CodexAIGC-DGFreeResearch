import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

universe v w x y
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type x} {D : Type y} [EnrichedCategory V D]

def enrichedCategoryOfHomMonos (F : C → D) (H : C → C → V)
    (i : ∀ X Y, H X Y ⟶ (F X ⟶[V] F Y)) [∀ X Y, Mono (i X Y)]
    (id : ∀ X, 𝟙_ V ⟶ H X X) (comp : ∀ X Y Z, H X Y ⊗ H Y Z ⟶ H X Z)
    (hi : ∀ X, id X ≫ i X X = eId V (F X))
    (hc : ∀ X Y Z, comp X Y Z ≫ i X Z = (i X Y ⊗ₘ i Y Z) ≫ eComp V (F X) (F Y) (F Z)) :
    EnrichedCategory V C where
  Hom := H
  id := id
  comp := comp
  id_comp X Y := by
    rw [← cancel_mono (i X Y)]
    simp only [Category.assoc, hc, Category.id_comp, tensorHom_def,
      ← comp_whiskerRight_assoc, hi]
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
  comp_id X Y := by
    rw [← cancel_mono (i X Y)]
    simp only [Category.assoc, hc, Category.id_comp, tensorHom_def',
      ← MonoidalCategory.whiskerLeft_comp_assoc, hi]
    rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
  assoc W X Y Z := by
    rw [← cancel_mono (i W Z)]
    simp only [Category.assoc, tensorHom_def, ← comp_whiskerRight_assoc, hc]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc]
    rw [← whisker_exchange_assoc (eComp V (F W) (F X) (F Y)) (i Y Z)]
    rw [← associator_inv_naturality_right_assoc, e_assoc]
    rw [whisker_exchange_assoc (i W X) (comp X Y Z)]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc _ (comp X Y Z) (i X Z), hc]
    simp only [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc]

end DGAlgebra
