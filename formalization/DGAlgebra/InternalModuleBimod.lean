import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.CategoryTheory.Monoidal.Mod_

open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type*} [Category C] [MonoidalCategory C] (A : Mon_ C)

def toBimodObj (M : Mod_ C A.X) : Bimod A (Mon_.trivial C) where
  X := M.X
  actLeft := γ[A.X,M.X]
  one_actLeft := Mod_Class.one_smul (M := A.X) M.X
  left_assoc := Mod_Class.mul_smul (M := A.X) M.X
  actRight := (ρ_ M.X).hom
  actRight_one := by
    change M.X ◁ 𝟙 (𝟙_ C) ≫ (ρ_ M.X).hom = _
    simp
  right_assoc := by
    change M.X ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ M.X).hom =
      (α_ M.X (𝟙_ C) (𝟙_ C)).inv ≫ (ρ_ M.X).hom ▷ (𝟙_ C) ≫ (ρ_ M.X).hom
    monoidal_coherence
  middle_assoc := by
    change γ[A.X,M.X] ▷ (𝟙_ C) ≫ (ρ_ M.X).hom =
      (α_ A.X M.X (𝟙_ C)).hom ≫ A.X ◁ (ρ_ M.X).hom ≫ γ[A.X,M.X]
    rw [rightUnitor_naturality]
    change (ρ_ (A.X ⊗ M.X)).hom ≫ γ[A.X,M.X] = _
    rw [rightUnitor_tensor_hom, Category.assoc]

def toBimod : Mod_ C A.X ⥤ Bimod A (Mon_.trivial C) where
  obj := toBimodObj A
  map f := {
    hom := f.hom
    left_act_hom := IsMod_Hom.smul_hom (A := A.X) (f := f.hom)
    right_act_hom := (rightUnitor_naturality f.hom).symm }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

def fromBimodObj (M : Bimod A (Mon_.trivial C)) : Mod_ C A.X where
  X := M.X
  mod := {
    smul := M.actLeft
    one_smul' := M.one_actLeft
    mul_smul' := M.left_assoc }

def fromBimod : Bimod A (Mon_.trivial C) ⥤ Mod_ C A.X where
  obj := fromBimodObj A
  map f := Mod_.Hom.mk' f.hom f.left_act_hom
  map_id _ := Mod_.hom_ext _ _ rfl
  map_comp _ _ := Mod_.hom_ext _ _ rfl

theorem unitRightAction (M : Bimod A (Mon_.trivial C)) : M.actRight = (ρ_ M.X).hom := by
  have h := M.actRight_one
  change M.X ◁ 𝟙 (𝟙_ C) ≫ M.actRight = _ at h
  simpa only [whiskerLeft_id, Category.id_comp] using h

def bimodEquivalence : Mod_ C A.X ≌ Bimod A (Mon_.trivial C) where
  functor := toBimod A
  inverse := fromBimod A
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro M N f
    apply Mod_.hom_ext
    change f.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ f.hom
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun M =>
    Bimod.isoOfIso (Iso.refl M.X) (by simp [fromBimod, toBimod, fromBimodObj, toBimodObj]) (by
      change (ρ_ M.X).hom ≫ 𝟙 M.X = 𝟙 M.X ▷ (𝟙_ C) ≫ M.actRight
      rw [Category.comp_id, id_whiskerRight, Category.id_comp, unitRightAction]))
    (by
      intro M N f
      apply Bimod.hom_ext
      change f.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ f.hom
      rw [Category.comp_id, Category.id_comp])

instance toBimod_faithful : (toBimod A).Faithful :=
  (bimodEquivalence A).isEquivalence_functor.faithful

instance toBimod_full : (toBimod A).Full :=
  (bimodEquivalence A).isEquivalence_functor.full

end DGAlgebra.InternalModule
