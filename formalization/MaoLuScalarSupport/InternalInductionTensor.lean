import MaoLuScalarSupport.InternalInductionAdjunction
import MaoLuScalarSupport.InternalModuleRestrictionTensor

universe u v
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalInduction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A B : Mon_ C}

theorem unit_generates (u : A ⟶ B) (M : Mod_ C A.X) :
    B.X ◁ (unit u M).hom ≫ γ[B.X,((functor u).obj M).X] = tensorπ u M := by
  rw [unit_hom]
  exact congrArg Mod_.Hom.hom (InternalModule.freeLift_unlift B.X (projection u M))

def tensorComparison (u : A ⟶ B) (M : Mod_ C A.X) (T : C) :
    (functor u).obj (InternalModule.rightTensor M T) ⟶
      InternalModule.rightTensor ((functor u).obj M) T :=
  lift u (InternalModule.rightTensorMap (unit u M) (𝟙 T) ≫
    (InternalModule.restrictRightTensorIso u ((functor u).obj M) T).inv)

@[reassoc]
theorem tensorπ_tensorComparison (u : A ⟶ B) (M : Mod_ C A.X) (T : C) :
    tensorπ u (InternalModule.rightTensor M T) ≫ (tensorComparison u M T).hom =
      (α_ B.X M.X T).inv ≫ tensorπ u M ▷ T := by
  unfold tensorComparison
  rw [tensorπ_lift]
  change B.X ◁ (((unit u M).hom ⊗ₘ 𝟙 T) ≫
    (InternalModule.restrictRightTensorIso u ((functor u).obj M) T).inv.hom) ≫
      ((α_ B.X ((functor u).obj M).X T).inv ≫ γ[B.X,((functor u).obj M).X] ▷ T) = _
  rw [InternalModule.restrictRightTensorIso_inv_hom]
  erw [Category.comp_id]
  rw [tensorHom_id]
  rw [← Category.assoc]
  erw [associator_inv_naturality_middle B.X (unit u M).hom T]
  rw [Category.assoc, ← comp_whiskerRight, unit_generates]

end DGAlgebra.InternalInduction
