import MaoLuScalarSupport.InternalBimoduleRestriction
import DGAlgebra.ModuleTensor

universe u v
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon_ C}

def rightActionHom (P : Bimod A B) :
    InternalModule.rightTensor (toLeftModule P) B.X ⟶ toLeftModule P :=
  Mod_.Hom.mk' P.actRight (by
    change ((α_ A.X P.X B.X).inv ≫ P.actLeft ▷ B.X) ≫ P.actRight =
      (A.X ◁ P.actRight) ≫ P.actLeft
    rw [Category.assoc, P.middle_assoc, Iso.inv_hom_id_assoc])

end DGAlgebra.InternalBimodule

namespace DGAlgebra
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem tensor_double_evaluation {P B E : C} (κ : B ⟶ E) (e : P ⊗ E ⟶ P) :
    (P ◁ (κ ⊗ₘ κ)) ≫ (α_ P E E).inv ≫ e ▷ E ≫ e =
      (α_ P B B).inv ≫ (P ◁ κ ≫ e) ▷ B ≫ (P ◁ κ ≫ e) := by
  simp only [tensorHom_def, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [associator_inv_naturality_right_assoc P E κ, whisker_exchange_assoc e κ,
    associator_inv_naturality_middle_assoc P κ B]

end DGAlgebra
