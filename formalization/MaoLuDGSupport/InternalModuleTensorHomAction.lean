import MaoLuDGSupport.ComplexClosed
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Mod_

universe u v
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {B A : Mon_ C} (M : Bimod B A) [Closed M.X]

def tensorHomAction (K : C) : A.X ⊗ (ihom M.X).obj K ⟶ (ihom M.X).obj K :=
  curry ((α_ M.X A.X ((ihom M.X).obj K)).inv ≫
    M.actRight ▷ ((ihom M.X).obj K) ≫ (ihom.ev M.X).app K)

theorem tensorHomAction_ev (K : C) :
    M.X ◁ tensorHomAction M K ≫ (ihom.ev M.X).app K =
      (α_ M.X A.X ((ihom M.X).obj K)).inv ≫
        M.actRight ▷ ((ihom M.X).obj K) ≫ (ihom.ev M.X).app K :=
  whiskerLeft_curry_ihom_ev_app M.X K _

theorem tensorHomAction_unit (K : C) :
    η[A.X] ▷ ((ihom M.X).obj K) ≫ tensorHomAction M K = (λ_ ((ihom M.X).obj K)).hom := by
  apply uncurry_injective
  rw [uncurry_natural_left, tensorHomAction, uncurry_curry, uncurry_eq]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, M.actRight_one]
  simp

theorem tensorHomAction_assoc (K : C) :
    μ[A.X] ▷ ((ihom M.X).obj K) ≫ tensorHomAction M K =
      (α_ A.X A.X ((ihom M.X).obj K)).hom ≫ A.X ◁ tensorHomAction M K ≫ tensorHomAction M K := by
  apply uncurry_injective
  simp only [uncurry_eq, whiskerLeft_comp, Category.assoc]
  rw [tensorHomAction_ev]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, M.right_assoc]
  simp only [comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  rw [tensorHomAction_ev]
  monoidal

end DGAlgebra.InternalModule

