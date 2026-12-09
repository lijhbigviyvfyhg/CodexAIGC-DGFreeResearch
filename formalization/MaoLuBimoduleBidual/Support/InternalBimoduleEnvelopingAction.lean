import MaoLuBimoduleBidual.Support.InternalTensorModuleRestriction
import MaoLuScalarSupport.InternalBimoduleRestriction
import MaoLuDGSupport.MonoidalFunctorModule

/-! A bimodule acts through the tensor product with the braided opposite algebra. -/

universe u v
open CategoryTheory MonoidalCategory MonoidalOpposite BraidedCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

def braidedOpposite (A : Mon_ C) : Mon_ C :=
  (unmopFunctor C).mapMon.obj ((Mon_Class.mopEquiv C).functor.obj A)

theorem braidedOpposite_mul (A : Mon_ C) :
    μ[(braidedOpposite A).X] = (β_ A.X A.X).hom ≫ μ[A.X] := rfl

theorem braidedOpposite_one (A : Mon_ C) : η[(braidedOpposite A).X] = η[A.X] :=
  Category.id_comp _

def toOppositeLeftModule {A B : Mon_ C} (P : Bimod B A) : Mod_ C (braidedOpposite A).X :=
  InternalModule.mapMonoidalObj (unmopFunctor C)
    ((Mon_Class.mopEquiv C).functor.obj A) (toRightModule P)

theorem toOppositeLeftModule_action {A B : Mon_ C} (P : Bimod B A) :
    (toOppositeLeftModule P).mod.smul = (β_ A.X P.X).hom ≫ P.actRight := rfl

theorem oppositeActions_commute {A B : Mon_ C} (P : Bimod B A) :
    (α_ A.X B.X P.X).hom ≫ A.X ◁ P.actLeft ≫ ((β_ A.X P.X).hom ≫ P.actRight) =
      (β_ A.X B.X).hom ▷ P.X ≫ (α_ B.X A.X P.X).hom ≫
        B.X ◁ ((β_ A.X P.X).hom ≫ P.actRight) ≫ P.actLeft := by
  calc
    _ = (α_ A.X B.X P.X).hom ≫ (β_ A.X (B.X ⊗ P.X)).hom ≫
        (P.actLeft ▷ A.X ≫ P.actRight) := by
      rw [← braiding_naturality_right_assoc]
    _ = (α_ A.X B.X P.X).hom ≫ (β_ A.X (B.X ⊗ P.X)).hom ≫
        ((α_ B.X P.X A.X).hom ≫ B.X ◁ P.actRight ≫ P.actLeft) := by rw [P.middle_assoc]
    _ = _ := by rw [braiding_tensor_right_hom]; monoidal

def envelopingModule {A B : Mon_ C} (P : Bimod B A) : Mod_ C (B ⊗ braidedOpposite A).X :=
  InternalModule.tensorJoinModule (toLeftModule P).mod (toOppositeLeftModule P).mod
    (oppositeActions_commute P)

theorem envelopingModule_action {A B : Mon_ C} (P : Bimod B A) :
    (envelopingModule P).mod.smul =
      (α_ B.X A.X P.X).hom ≫ B.X ◁ ((β_ A.X P.X).hom ≫ P.actRight) ≫ P.actLeft := rfl

def toEnvelopingModule (B A : Mon_ C) : Bimod B A ⥤ Mod_ C (B ⊗ braidedOpposite A).X where
  obj := envelopingModule
  map {P Q} f := Mod_.Hom.mk' f.hom (by
    change InternalModule.tensorJoinAction P.actLeft ((β_ A.X P.X).hom ≫ P.actRight) ≫ f.hom =
      (B.X ⊗ A.X) ◁ f.hom ≫
        InternalModule.tensorJoinAction Q.actLeft ((β_ A.X Q.X).hom ≫ Q.actRight)
    apply InternalModule.tensorJoinAction_hom
    · exact f.left_act_hom
    · change ((β_ A.X P.X).hom ≫ P.actRight) ≫ f.hom =
        A.X ◁ f.hom ≫ (β_ A.X Q.X).hom ≫ Q.actRight
      rw [Category.assoc, f.right_act_hom, braiding_naturality_right_assoc])
  map_id _ := Mod_.hom_ext _ _ rfl
  map_comp _ _ := Mod_.hom_ext _ _ rfl

end DGAlgebra.InternalBimodule
