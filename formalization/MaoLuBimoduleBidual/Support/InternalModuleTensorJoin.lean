import Mathlib.CategoryTheory.Monoidal.Mod_
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! Two commuting internal actions combine to an action of the tensor product monoid. -/

universe u v
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A B X Y : C} [Mon_Class A] [Mon_Class B]

def tensorJoinAction (a : A ⊗ X ⟶ X) (b : B ⊗ X ⟶ X) : (A ⊗ B) ⊗ X ⟶ X :=
  (α_ A B X).hom ≫ A ◁ b ≫ a

theorem tensorJoinAction_one (a : A ⊗ X ⟶ X) (b : B ⊗ X ⟶ X)
    (ha : η[A] ▷ X ≫ a = (λ_ X).hom) (hb : η[B] ▷ X ≫ b = (λ_ X).hom) :
    η[A ⊗ B] ▷ X ≫ tensorJoinAction a b = (λ_ X).hom := by
  change (((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B])) ▷ X) ≫
    ((α_ A B X).hom ≫ A ◁ b ≫ a) = (λ_ X).hom
  calc
    _ = 𝟙 _ ⊗≫ (η[A] ▷ ((𝟙_ C) ⊗ X)) ⊗≫ A ◁ (η[B] ▷ X ≫ b) ⊗≫ a := by
      rw [tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ▷ ((𝟙_ C) ⊗ X)) ⊗≫ A ◁ (λ_ X).hom ⊗≫ a := by rw [hb]
    _ = (η[A] ▷ X) ≫ a := by monoidal
    _ = (λ_ X).hom := ha

set_option maxHeartbeats 600000 in
theorem tensorJoinAction_assoc (a : A ⊗ X ⟶ X) (b : B ⊗ X ⟶ X)
    (ha : μ[A] ▷ X ≫ a = (α_ A A X).hom ≫ A ◁ a ≫ a)
    (hb : μ[B] ▷ X ≫ b = (α_ B B X).hom ≫ B ◁ b ≫ b)
    (hc : (α_ B A X).hom ≫ B ◁ a ≫ b =
      (β_ B A).hom ▷ X ≫ (α_ A B X).hom ≫ A ◁ b ≫ a) :
    μ[A ⊗ B] ▷ X ≫ tensorJoinAction a b =
      (α_ (A ⊗ B) (A ⊗ B) X).hom ≫ (A ⊗ B) ◁ tensorJoinAction a b ≫ tensorJoinAction a b := by
  trans (𝟙 _ ⊗≫ ((A ◁ (β_ B A).hom) ▷ (B ⊗ X)) ⊗≫
    A ◁ A ◁ B ◁ b ⊗≫ A ◁ A ◁ b ⊗≫ A ◁ a ⊗≫ a)
  · change ((tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ▷ X) ≫ tensorJoinAction a b = _
    calc
      _ = (tensorμ A B A B ▷ X) ≫ (α_ (A ⊗ A) (B ⊗ B) X).hom ≫
          (μ[A] ▷ ((B ⊗ B) ⊗ X)) ≫ A ◁ (μ[B] ▷ X ≫ b) ≫ a := by
            dsimp only [tensorJoinAction]; rw [tensorHom_def]; monoidal
      _ = (tensorμ A B A B ▷ X) ≫ (α_ (A ⊗ A) (B ⊗ B) X).hom ≫
          (A ⊗ A) ◁ (μ[B] ▷ X ≫ b) ≫ (μ[A] ▷ X) ≫ a := by
            rw [← whisker_exchange_assoc (μ[A]) (μ[B] ▷ X ≫ b)]
      _ = 𝟙 _ ⊗≫ (tensorμ A B A B ▷ X) ⊗≫
          (A ⊗ A) ◁ (μ[B] ▷ X ≫ b) ⊗≫ (μ[A] ▷ X ≫ a) := by monoidal
      _ = 𝟙 _ ⊗≫ (tensorμ A B A B ▷ X) ⊗≫
          (A ⊗ A) ◁ ((α_ B B X).hom ≫ B ◁ b ≫ b) ⊗≫
            ((α_ A A X).hom ≫ A ◁ a ≫ a) := by rw [hb, ha]
      _ = _ := by dsimp only [tensorμ]; monoidal
  · symm
    calc
      _ = 𝟙 _ ⊗≫ A ◁ B ◁ A ◁ b ⊗≫
          A ◁ ((α_ B A X).hom ≫ B ◁ a ≫ b) ⊗≫ a := by
            dsimp only [tensorJoinAction]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ B ◁ A ◁ b ⊗≫
          A ◁ ((β_ B A).hom ▷ X ≫ (α_ A B X).hom ≫ A ◁ b ≫ a) ⊗≫ a := by rw [hc]
      _ = 𝟙 _ ⊗≫ A ◁ (((B ⊗ A) ◁ b) ≫ (β_ B A).hom ▷ X) ⊗≫
          A ◁ A ◁ b ⊗≫ A ◁ a ⊗≫ a := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ ((β_ B A).hom ▷ (B ⊗ X) ≫ (A ⊗ B) ◁ b) ⊗≫
          A ◁ A ◁ b ⊗≫ A ◁ a ⊗≫ a := by rw [← whisker_exchange]
      _ = _ := by monoidal

def tensorJoinModule (a : Mod_Class A X) (b : Mod_Class B X)
    (hc : (α_ B A X).hom ≫ B ◁ a.smul ≫ b.smul =
      (β_ B A).hom ▷ X ≫ (α_ A B X).hom ≫ A ◁ b.smul ≫ a.smul) : Mod_ C (A ⊗ B) where
  X := X
  mod := {
    smul := tensorJoinAction a.smul b.smul
    one_smul' := tensorJoinAction_one _ _ a.one_smul' b.one_smul'
    mul_smul' := tensorJoinAction_assoc _ _ a.mul_smul' b.mul_smul' hc }

end DGAlgebra.InternalModule
