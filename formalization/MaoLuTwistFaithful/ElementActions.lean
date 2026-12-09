import MaoLuDPicTwists

namespace MaoLuTwistFaithful
open CategoryTheory MonoidalCategory
noncomputable section
universe u v
variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
variable (A B : Mon_ V)

def leftElementAction (a : 𝟙_ V ⟶ A.X) :
    (Bimod.forget A : Bimod A B ⥤ V) ⟶ Bimod.forget A where
  app M := (λ_ M.X).inv ≫ a ▷ M.X ≫ M.actLeft
  naturality M N f := by
    change f.hom ≫ (λ_ N.X).inv ≫ a ▷ N.X ≫ N.actLeft =
      ((λ_ M.X).inv ≫ a ▷ M.X ≫ M.actLeft) ≫ f.hom
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, ←f.left_act_hom]
    simp only [Category.assoc]

def rightElementAction (b : 𝟙_ V ⟶ B.X) :
    (Bimod.forget A : Bimod A B ⥤ V) ⟶ Bimod.forget A where
  app M := (ρ_ M.X).inv ≫ M.X ◁ b ≫ M.actRight
  naturality M N f := by
    change f.hom ≫ (ρ_ N.X).inv ≫ N.X ◁ b ≫ N.actRight =
      ((ρ_ M.X).inv ≫ M.X ◁ b ≫ M.actRight) ≫ f.hom
    rw [rightUnitor_inv_naturality_assoc, ←whisker_exchange_assoc, ←f.right_act_hom]
    simp only [Category.assoc]

end
end MaoLuTwistFaithful
