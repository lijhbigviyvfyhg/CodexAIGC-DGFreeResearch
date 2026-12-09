import MaoLuBimoduleBidual.Support.InternalBimoduleEnvelopingAction

/-! The right action recovered from a left module over the opposite monoid. -/

universe u v
open CategoryTheory MonoidalCategory MonoidalOpposite BraidedCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

theorem braidedOpposite_mul_cancel (A : Mon_ C) :
    (β_ A.X A.X).hom ≫ μ[(braidedOpposite A).X] = μ[A.X] := by
  rw [braidedOpposite_mul, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

def oppositeModuleRightAction (A : Mon_ C) (M : Mod_ C (braidedOpposite A).X) :
    M.X ⊗ A.X ⟶ M.X := (β_ M.X A.X).hom ≫ M.mod.smul

theorem oppositeModuleRightAction_one (A : Mon_ C) (M : Mod_ C (braidedOpposite A).X) :
    M.X ◁ η[A.X] ≫ oppositeModuleRightAction A M = (ρ_ M.X).hom := by
  let N := InternalModule.mapMonoidalObj (mopFunctor C) (braidedOpposite A) M
  have h := congrArg Quiver.Hom.unmop N.mod.one_smul'
  change M.X ◁ (𝟙 _ ≫ (𝟙 _ ≫ η[A.X])) ≫ oppositeModuleRightAction A M = _ at h
  simpa only [Category.id_comp] using h

theorem oppositeModuleRightAction_assoc (A : Mon_ C) (M : Mod_ C (braidedOpposite A).X) :
    M.X ◁ μ[A.X] ≫ oppositeModuleRightAction A M =
      (α_ M.X A.X A.X).inv ≫ oppositeModuleRightAction A M ▷ A.X ≫
        oppositeModuleRightAction A M := by
  let N := InternalModule.mapMonoidalObj (mopFunctor C) (braidedOpposite A) M
  have h := congrArg Quiver.Hom.unmop N.mod.mul_smul'
  change M.X ◁ ((β_ A.X A.X).hom ≫ μ[(braidedOpposite A).X]) ≫
    oppositeModuleRightAction A M =
      (α_ M.X A.X A.X).inv ≫ oppositeModuleRightAction A M ▷ A.X ≫
        oppositeModuleRightAction A M at h
  rwa [braidedOpposite_mul_cancel] at h

theorem oppositeActions_middle {A B X : C} (a : B ⊗ X ⟶ X) (c : A ⊗ X ⟶ X)
    (hc : (α_ A B X).hom ≫ A ◁ a ≫ c =
      (β_ A B).hom ▷ X ≫ (α_ B A X).hom ≫ B ◁ c ≫ a) :
    a ▷ A ≫ ((β_ X A).hom ≫ c) =
      (α_ B X A).hom ≫ B ◁ ((β_ X A).hom ≫ c) ≫ a := by
  calc
    _ = (β_ (B ⊗ X) A).hom ≫ A ◁ a ≫ c := by rw [braiding_naturality_left_assoc]
    _ = 𝟙 _ ⊗≫ B ◁ (β_ X A).hom ⊗≫ (β_ B A).hom ▷ X ⊗≫
        ((α_ A B X).hom ≫ A ◁ a ≫ c) := by rw [braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ B ◁ (β_ X A).hom ⊗≫ (β_ B A).hom ▷ X ⊗≫
        ((β_ A B).hom ▷ X ≫ (α_ B A X).hom ≫ B ◁ c ≫ a) := by rw [hc]
    _ = 𝟙 _ ⊗≫ B ◁ (β_ X A).hom ⊗≫
        (((β_ B A).hom ≫ (β_ A B).hom) ▷ X) ⊗≫ B ◁ c ⊗≫ a := by
      rw [comp_whiskerRight]; monoidal
    _ = _ := by rw [SymmetricCategory.symmetry, id_whiskerRight]; monoidal

end DGAlgebra.InternalBimodule
