import MaoLuBimoduleBidual.Support.InternalTensorModuleRestriction
import MaoLuBimoduleBidual.Support.InternalModuleUnderlyingIso
import DGAlgebra.ModuleFreeAdjunction

/-! Tensor regular modules restrict to free modules in a braided monoidal category. -/

universe u v
set_option maxHeartbeats 10000
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Mon_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

theorem tensorRegular_restrictLeft_action (A B : Mon_ C) :
    (tensorMonoidLeft A B).hom ▷ (A.X ⊗ B.X) ≫ μ[(A ⊗ B).X] =
      (α_ A.X A.X B.X).inv ≫ μ[A.X] ▷ B.X := by
  rw [tensorMonoidLeft_hom, ← id_tensorHom]
  change ((ρ_ A.X).inv ≫ (𝟙 A.X ⊗ₘ η[B.X])) ▷ (A.X ⊗ B.X) ≫
    (tensorμ A.X B.X A.X B.X ≫ (μ[A.X] ⊗ₘ μ[B.X])) = _
  rw [comp_whiskerRight, Category.assoc, tensorμ_natural_left_assoc, ← tensor_comp]
  simp only [id_whiskerRight, Category.id_comp, Mon_Class.one_mul]
  dsimp only [tensorμ]
  rw [braiding_tensorUnit_left]
  monoidal

def tensorRegularRestrictLeftIso (A B : Mon_ C) :
    (Mod_.comap (tensorMonoidLeft A B).hom).obj (Mod_.regular (A ⊗ B).X) ≅
      (freeFunctor A.X).obj B.X where
  hom := Mod_.Hom.mk' (𝟙 _) (by
    change ((tensorMonoidLeft A B).hom ▷ (A.X ⊗ B.X) ≫ μ[(A ⊗ B).X]) ≫ 𝟙 _ =
      (A.X ◁ 𝟙 _) ≫ ((α_ A.X A.X B.X).inv ≫ μ[A.X] ▷ B.X)
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact tensorRegular_restrictLeft_action A B)
  inv := Mod_.Hom.mk' (𝟙 _) (by
    change ((α_ A.X A.X B.X).inv ≫ μ[A.X] ▷ B.X) ≫ 𝟙 _ =
      (A.X ◁ 𝟙 _) ≫ ((tensorMonoidLeft A B).hom ▷ (A.X ⊗ B.X) ≫ μ[(A ⊗ B).X])
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp]
    exact (tensorRegular_restrictLeft_action A B).symm)
  hom_inv_id := by apply Mod_.hom_ext; exact Category.id_comp _
  inv_hom_id := by apply Mod_.hom_ext; exact Category.id_comp _

end DGAlgebra.InternalModule
