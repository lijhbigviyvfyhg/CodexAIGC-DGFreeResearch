import DGAlgebra.ModuleTransport
import MaoLuScalarSupport.InternalBimoduleRestriction

universe u v
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon_ C}

def restrictRightTensorIso (u : A ⟶ B) (M : Mod_ C B.X) (T : C) :
    (Mod_.comap u.hom).obj (rightTensor M T) ≅ rightTensor ((Mod_.comap u.hom).obj M) T := by
  let e : ((Mod_.comap u.hom).obj (rightTensor M T)).X ≅
      (rightTensor ((Mod_.comap u.hom).obj M) T).X := Iso.refl _
  letI : IsMod_Hom A.X e.hom := ⟨by
    change (u.hom ▷ (M.X ⊗ T) ≫ (α_ B.X M.X T).inv ≫ γ[B.X,M.X] ▷ T) ≫ 𝟙 _ =
      (A.X ◁ 𝟙 _) ≫ ((α_ A.X M.X T).inv ≫ (u.hom ▷ M.X ≫ γ[B.X,M.X]) ▷ T)
    simp only [Category.comp_id, whiskerLeft_id, Category.id_comp,
      comp_whiskerRight, associator_inv_naturality_left_assoc]⟩
  exact isoOfUnderlyingIso e

@[simp]
theorem restrictRightTensorIso_hom_hom (u : A ⟶ B) (M : Mod_ C B.X) (T : C) :
    (restrictRightTensorIso u M T).hom.hom = 𝟙 (M.X ⊗ T) := rfl

@[simp]
theorem restrictRightTensorIso_inv_hom (u : A ⟶ B) (M : Mod_ C B.X) (T : C) :
    (restrictRightTensorIso u M T).inv.hom = 𝟙 (M.X ⊗ T) := rfl

end DGAlgebra.InternalModule
