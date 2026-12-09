import MaoLuDGSupport.ModuleLimits
import MaoLuDGSupport.ComplexClosed

universe u v w w'
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  (A : C) [Mon_Class A] {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C]
  (F : J ⥤ Mod_ C A)

def colimitActionCocone : Cocone ((F ⋙ Mod_.forget A) ⋙ tensorLeft A) where
  pt := colimit (F ⋙ Mod_.forget A)
  ι := {
    app := fun j => γ[A,(F.obj j).X] ≫ colimit.ι (F ⋙ Mod_.forget A) j
    naturality := by
      intro j j' f
      dsimp
      have hf : γ[A,(F.obj j).X] ≫ (F.map f).hom =
          A ◁ (F.map f).hom ≫ γ[A,(F.obj j').X] := IsMod_Hom.smul_hom (A := A) (f := (F.map f).hom)
      rw [Category.comp_id, ← Category.assoc, ← hf, Category.assoc]
      exact congrArg (γ[A,(F.obj j).X] ≫ ·) (colimit.w (F ⋙ Mod_.forget A) f) }

def colimitAction : A ⊗ colimit (F ⋙ Mod_.forget A) ⟶ colimit (F ⋙ Mod_.forget A) :=
  (isColimitOfPreserves (tensorLeft A) (colimit.isColimit (F ⋙ Mod_.forget A))).desc
    (colimitActionCocone A F)

@[reassoc]
theorem colimit_ι_action (j : J) :
    A ◁ colimit.ι (F ⋙ Mod_.forget A) j ≫ colimitAction A F =
      γ[A,(F.obj j).X] ≫ colimit.ι (F ⋙ Mod_.forget A) j :=
  (isColimitOfPreserves (tensorLeft A) (colimit.isColimit (F ⋙ Mod_.forget A))).fac _ j

def colimitModClass : Mod_Class A (colimit (F ⋙ Mod_.forget A)) where
  smul := colimitAction A F
  one_smul' := by
    change η[A] ▷ colimit (F ⋙ Mod_.forget A) ≫ colimitAction A F =
      (λ_ (colimit (F ⋙ Mod_.forget A))).hom
    apply (isColimitOfPreserves (tensorLeft (𝟙_ C))
      (colimit.isColimit (F ⋙ Mod_.forget A))).hom_ext
    intro j
    change (𝟙_ C) ◁ colimit.ι (F ⋙ Mod_.forget A) j ≫
      (η[A] ▷ colimit (F ⋙ Mod_.forget A) ≫ colimitAction A F) =
        (𝟙_ C) ◁ colimit.ι (F ⋙ Mod_.forget A) j ≫ (λ_ _).hom
    have hunit : η[A] ▷ (F.obj j).X ≫ γ[A,(F.obj j).X] = (λ_ (F.obj j).X).hom :=
      Mod_Class.one_smul (M := A) (F.obj j).X
    rw [whisker_exchange_assoc, colimit_ι_action, ← Category.assoc]
    erw [hunit]
    exact (leftUnitor_naturality _).symm
  mul_smul' := by
    change μ[A] ▷ colimit (F ⋙ Mod_.forget A) ≫ colimitAction A F =
      (α_ A A (colimit (F ⋙ Mod_.forget A))).hom ≫ A ◁ colimitAction A F ≫ colimitAction A F
    apply (isColimitOfPreserves (tensorLeft (A ⊗ A))
      (colimit.isColimit (F ⋙ Mod_.forget A))).hom_ext
    intro j
    change (A ⊗ A) ◁ colimit.ι (F ⋙ Mod_.forget A) j ≫
      (μ[A] ▷ colimit (F ⋙ Mod_.forget A) ≫ colimitAction A F) =
        (A ⊗ A) ◁ colimit.ι (F ⋙ Mod_.forget A) j ≫
          ((α_ A A (colimit (F ⋙ Mod_.forget A))).hom ≫ A ◁ colimitAction A F ≫ colimitAction A F)
    have hmul : μ[A] ▷ (F.obj j).X ≫ γ[A,(F.obj j).X] =
        (α_ A A (F.obj j).X).hom ≫ A ◁ γ[A,(F.obj j).X] ≫ γ[A,(F.obj j).X] :=
      Mod_Class.mul_smul (M := A) (F.obj j).X
    rw [whisker_exchange_assoc, colimit_ι_action, ← Category.assoc]
    erw [hmul]
    rw [associator_naturality_right_assoc]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, colimit_ι_action, whiskerLeft_comp, Category.assoc,
      colimit_ι_action]

    rfl

def colimitModule : Mod_ C A where
  X := colimit (F ⋙ Mod_.forget A)
  mod := colimitModClass A F

end DGAlgebra.InternalModule


