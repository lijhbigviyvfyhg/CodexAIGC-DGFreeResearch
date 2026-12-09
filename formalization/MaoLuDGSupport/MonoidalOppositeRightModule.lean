import DGAlgebra.InternalModuleBimod
import Mathlib.CategoryTheory.Monoidal.Opposite.Mon_

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type*} [Category C] [MonoidalCategory C] (A : Mon_ C)

abbrev RightModuleInMonoidalOpposite := Mod_ Cᴹᵒᵖ (mop A.X)

def toRightBimodObj (M : RightModuleInMonoidalOpposite A) : Bimod (Mon_.trivial C) A where
  X := unmop M.X
  actLeft := (λ_ (unmop M.X)).hom
  one_actLeft := by
    change 𝟙 (𝟙_ C) ▷ unmop M.X ≫ (λ_ (unmop M.X)).hom = _
    simp
  left_assoc := by
    change (λ_ (𝟙_ C)).hom ▷ unmop M.X ≫ (λ_ (unmop M.X)).hom =
      (α_ (𝟙_ C) (𝟙_ C) (unmop M.X)).hom ≫
        (𝟙_ C) ◁ (λ_ (unmop M.X)).hom ≫ (λ_ (unmop M.X)).hom
    monoidal_coherence
  actRight := (γ[mop A.X,M.X]).unmop
  actRight_one := by
    have h := congrArg Quiver.Hom.unmop (Mod_Class.one_smul (M := mop A.X) M.X)
    exact h
  right_assoc := by
    have h := congrArg Quiver.Hom.unmop (Mod_Class.mul_smul (M := mop A.X) M.X)
    exact h
  middle_assoc := by
    change (λ_ (unmop M.X)).hom ▷ A.X ≫ (γ[mop A.X,M.X]).unmop =
      (α_ (𝟙_ C) (unmop M.X) A.X).hom ≫
        (𝟙_ C) ◁ (γ[mop A.X,M.X]).unmop ≫ (λ_ (unmop M.X)).hom
    rw [leftUnitor_naturality]
    rw [leftUnitor_tensor_hom, Category.assoc, Iso.hom_inv_id_assoc]

def toRightBimod : RightModuleInMonoidalOpposite A ⥤ Bimod (Mon_.trivial C) A where
  obj := toRightBimodObj A
  map {M N} f := {
    hom := f.hom.unmop
    left_act_hom := (leftUnitor_naturality f.hom.unmop).symm
    right_act_hom := by
      exact congrArg Quiver.Hom.unmop
        (IsMod_Hom.smul_hom (A := mop A.X) (f := f.hom)) }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

def fromRightBimodObj (M : Bimod (Mon_.trivial C) A) : RightModuleInMonoidalOpposite A where
  X := mop M.X
  mod := {
    smul := M.actRight.mop
    one_smul' := by
      apply Quiver.Hom.unmop_inj
      exact M.actRight_one
    mul_smul' := by
      apply Quiver.Hom.unmop_inj
      exact M.right_assoc }

def fromRightBimod : Bimod (Mon_.trivial C) A ⥤ RightModuleInMonoidalOpposite A where
  obj := fromRightBimodObj A
  map f := Mod_.Hom.mk' f.hom.mop (by
    apply Quiver.Hom.unmop_inj
    exact f.right_act_hom)
  map_id _ := Mod_.hom_ext _ _ rfl
  map_comp _ _ := Mod_.hom_ext _ _ rfl

theorem unitLeftAction (M : Bimod (Mon_.trivial C) A) : M.actLeft = (λ_ M.X).hom := by
  have h := M.one_actLeft
  change 𝟙 (𝟙_ C) ▷ M.X ≫ M.actLeft = _ at h
  simpa only [id_whiskerRight, Category.id_comp] using h

def rightBimodEquivalence : RightModuleInMonoidalOpposite A ≌ Bimod (Mon_.trivial C) A where
  functor := toRightBimod A
  inverse := fromRightBimod A
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    apply Mod_.hom_ext
    change f.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ f.hom
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun M =>
    Bimod.isoOfIso (Iso.refl M.X) (by
      change (λ_ M.X).hom ≫ 𝟙 M.X = (𝟙_ C) ◁ 𝟙 M.X ≫ M.actLeft
      rw [Category.comp_id, whiskerLeft_id, Category.id_comp, unitLeftAction]) (by
      change M.actRight ≫ 𝟙 M.X = 𝟙 M.X ▷ A.X ≫ M.actRight
      rw [Category.comp_id, id_whiskerRight, Category.id_comp]))
    (by
      intro M N f
      apply Bimod.hom_ext
      change f.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ f.hom
      rw [Category.comp_id, Category.id_comp])

end DGAlgebra.InternalModule
