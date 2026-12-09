import MaoLuDGSupport.MonoidalOppositeRightModule

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type*} [Category C] [MonoidalCategory C] {A B D : Mon_ C}

def toLeftModule (M : Bimod A B) : Mod_ C A.X where
  X := M.X
  mod := {
    smul := M.actLeft
    one_smul' := M.one_actLeft
    mul_smul' := M.left_assoc }

def toRightModule (M : Bimod A B) : Mod_ Cᴹᵒᵖ (mop B.X) where
  X := mop M.X
  mod := {
    smul := M.actRight.mop
    one_smul' := by
      apply Quiver.Hom.unmop_inj
      exact M.actRight_one
    mul_smul' := by
      apply Quiver.Hom.unmop_inj
      exact M.right_assoc }

def restrictLeftObj (u : A ⟶ B) (M : Bimod B D) : Bimod A D :=
  let N := (Mod_.comap u.hom).obj (toLeftModule M)
  { X := M.X
    actLeft := N.mod.smul
    one_actLeft := Mod_Class.one_smul (M := A.X) N.X
    left_assoc := Mod_Class.mul_smul (M := A.X) N.X
    actRight := M.actRight
    actRight_one := M.actRight_one
    right_assoc := M.right_assoc
    middle_assoc := by
      change (u.hom ▷ M.X ≫ M.actLeft) ▷ D.X ≫ M.actRight =
        (α_ A.X M.X D.X).hom ≫ A.X ◁ M.actRight ≫ (u.hom ▷ M.X ≫ M.actLeft)
      simp only [comp_whiskerRight, Category.assoc]
      rw [M.middle_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc] }

def restrictRightObj (u : A ⟶ B) (M : Bimod D B) : Bimod D A :=
  let N := (Mod_.comap u.hom.mop).obj (toRightModule M)
  { X := M.X
    actLeft := M.actLeft
    one_actLeft := M.one_actLeft
    left_assoc := M.left_assoc
    actRight := N.mod.smul.unmop
    actRight_one := congrArg Quiver.Hom.unmop (Mod_Class.one_smul (M := mop A.X) N.X)
    right_assoc := congrArg Quiver.Hom.unmop (Mod_Class.mul_smul (M := mop A.X) N.X)
    middle_assoc := by
      change M.actLeft ▷ A.X ≫ (M.X ◁ u.hom ≫ M.actRight) =
        (α_ D.X M.X A.X).hom ≫ D.X ◁ (M.X ◁ u.hom ≫ M.actRight) ≫ M.actLeft
      simp only [whiskerLeft_comp, Category.assoc]
      rw [← whisker_exchange_assoc, M.middle_assoc, associator_naturality_right_assoc] }

def restrictLeft (u : A ⟶ B) : Bimod B D ⥤ Bimod A D where
  obj := restrictLeftObj u
  map {M N} f := {
    hom := f.hom
    left_act_hom := by
      change (u.hom ▷ M.X ≫ M.actLeft) ≫ f.hom = (A.X ◁ f.hom) ≫ (u.hom ▷ N.X ≫ N.actLeft)
      rw [Category.assoc, f.left_act_hom, ← Category.assoc, ← whisker_exchange, Category.assoc]
    right_act_hom := f.right_act_hom }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

def restrictRight (u : A ⟶ B) : Bimod D B ⥤ Bimod D A where
  obj := restrictRightObj u
  map {M N} f := {
    hom := f.hom
    left_act_hom := f.left_act_hom
    right_act_hom := by
      change (M.X ◁ u.hom ≫ M.actRight) ≫ f.hom = (f.hom ▷ A.X) ≫ (N.X ◁ u.hom ≫ N.actRight)
      rw [Category.assoc, f.right_act_hom, ← Category.assoc, whisker_exchange, Category.assoc] }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

end DGAlgebra.InternalBimodule
