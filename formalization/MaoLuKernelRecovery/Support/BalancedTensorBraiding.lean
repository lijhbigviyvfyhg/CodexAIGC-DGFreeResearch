import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! The actual braiding interchanges the two balanced tensor relations. -/

universe u v
open CategoryTheory MonoidalCategory BraidedCategory
noncomputable section
namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

def reverseTensorSwap (P A Q : C) : (Q ⊗ A) ⊗ P ⟶ (P ⊗ A) ⊗ Q :=
  (β_ (Q ⊗ A) P).hom ≫ P ◁ (β_ Q A).hom ≫ (α_ P A Q).inv

theorem reverseTensorSwap_eq (P A Q : C) :
    (α_ Q A P).hom ≫ Q ◁ (β_ A P).hom ≫ (β_ Q (P ⊗ A)).hom = reverseTensorSwap P A Q := by
  rw [reverseTensorSwap, braiding_tensor_right_hom, braiding_tensor_left_hom]
  simp only [Category.assoc]

theorem reverseTensorSwap_left {P A Q : C} (b : A ⊗ Q ⟶ Q) :
    (((β_ Q A).hom ≫ b) ▷ P) ≫ (β_ Q P).hom =
      reverseTensorSwap P A Q ≫ (α_ P A Q).hom ≫ P ◁ b := by
  rw [comp_whiskerRight, Category.assoc, braiding_naturality_left,
    ← Category.assoc, braiding_naturality_left]
  simp only [reverseTensorSwap, Category.assoc, Iso.inv_hom_id_assoc]

theorem reverseTensorSwap_right {P A Q : C} (a : P ⊗ A ⟶ P) :
    (α_ Q A P).hom ≫ Q ◁ ((β_ A P).hom ≫ a) ≫ (β_ Q P).hom =
      reverseTensorSwap P A Q ≫ (a ▷ Q) := by
  calc
    _ = ((α_ Q A P).hom ≫ Q ◁ (β_ A P).hom ≫ (β_ Q (P ⊗ A)).hom) ≫ (a ▷ Q) := by
      simp only [whiskerLeft_comp, Category.assoc]
      rw [braiding_naturality_right Q a]
    _ = _ := congrArg (fun t => t ≫ (a ▷ Q)) (reverseTensorSwap_eq P A Q)

theorem balanced_flip_condition {P A Q T : C}
    (a : P ⊗ A ⟶ P) (b : A ⊗ Q ⟶ Q) (k : P ⊗ Q ⟶ T)
    (h : (a ▷ Q) ≫ k = (α_ P A Q).hom ≫ P ◁ b ≫ k) :
    (((β_ Q A).hom ≫ b) ▷ P) ≫ (β_ Q P).hom ≫ k =
      (α_ Q A P).hom ≫ Q ◁ ((β_ A P).hom ≫ a) ≫ (β_ Q P).hom ≫ k := by
  calc
    _ = reverseTensorSwap P A Q ≫ ((α_ P A Q).hom ≫ P ◁ b ≫ k) := by
      rw [← Category.assoc, reverseTensorSwap_left]
      simp only [Category.assoc]
    _ = reverseTensorSwap P A Q ≫ ((a ▷ Q) ≫ k) := by rw [← h]
    _ = _ := by
      rw [← Category.assoc, ← reverseTensorSwap_right]
      simp only [Category.assoc]

theorem tensorFlip_left_action_coherence (P A Q : C) :
    (α_ A Q P).inv ≫ ((β_ A Q).hom ▷ P) ≫ (β_ (Q ⊗ A) P).hom =
      A ◁ (β_ Q P).hom ≫ (β_ A (P ⊗ Q)).hom ≫ (α_ P Q A).hom := by
  simpa only [braiding_tensor_left_hom, braiding_tensor_right_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using yang_baxter A Q P

theorem tensorFlip_right_action_coherence (P A Q : C) :
    (α_ Q P A).hom ≫ Q ◁ (β_ P A).hom ≫ (β_ Q (A ⊗ P)).hom =
      ((β_ Q P).hom ▷ A) ≫ (β_ (P ⊗ Q) A).hom ≫ (α_ A P Q).inv := by
  calc
    _ = reverseTensorSwap A P Q := reverseTensorSwap_eq A P Q
    _ = _ := by
      dsimp only [reverseTensorSwap]
      rw [← braiding_naturality_left_assoc]

end DGAlgebra
