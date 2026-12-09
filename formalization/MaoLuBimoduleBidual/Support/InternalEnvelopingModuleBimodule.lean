import MaoLuBimoduleBidual.Support.InternalOppositeModuleRightAction
import MaoLuBimoduleBidual.Support.InternalModuleUnderlyingIso

/-! Recover a bimodule from a module over the tensor product with the opposite. -/

universe u v
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

def fromEnvelopingModuleObj (B A : Mon_ C) (M : Mod_ C (B ⊗ braidedOpposite A).X) :
    Bimod B A where
  X := M.X
  actLeft := (InternalModule.tensorRestrictLeft B (braidedOpposite A) M).mod.smul
  one_actLeft := (InternalModule.tensorRestrictLeft B (braidedOpposite A) M).mod.one_smul'
  left_assoc := (InternalModule.tensorRestrictLeft B (braidedOpposite A) M).mod.mul_smul'
  actRight := oppositeModuleRightAction A (InternalModule.tensorRestrictRight B (braidedOpposite A) M)
  actRight_one := oppositeModuleRightAction_one A
    (InternalModule.tensorRestrictRight B (braidedOpposite A) M)
  right_assoc := oppositeModuleRightAction_assoc A
    (InternalModule.tensorRestrictRight B (braidedOpposite A) M)
  middle_assoc := oppositeActions_middle _ _
    (InternalModule.tensorRestrict_commute B (braidedOpposite A) M)

def fromEnvelopingModule (B A : Mon_ C) : Mod_ C (B ⊗ braidedOpposite A).X ⥤ Bimod B A where
  obj := fromEnvelopingModuleObj B A
  map {M N} f := {
    hom := f.hom
    left_act_hom := by
      exact IsMod_Hom.smul_hom (A := B.X)
        (f := ((Mod_.comap (InternalModule.tensorMonoidLeft B (braidedOpposite A)).hom).map f).hom)
    right_act_hom := by
      have h := IsMod_Hom.smul_hom (A := (braidedOpposite A).X)
        (f := ((Mod_.comap (InternalModule.tensorMonoidRight B (braidedOpposite A)).hom).map f).hom)
      change (InternalModule.tensorRestrictRight B (braidedOpposite A) M).mod.smul ≫ f.hom =
        A.X ◁ f.hom ≫ (InternalModule.tensorRestrictRight B (braidedOpposite A) N).mod.smul at h
      change ((β_ M.X A.X).hom ≫ _) ≫ f.hom = f.hom ▷ A.X ≫ (β_ N.X A.X).hom ≫ _
      rw [Category.assoc, h, braiding_naturality_left_assoc] }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

theorem fromToEnveloping_left {A B : Mon_ C} (P : Bimod B A) :
    (fromEnvelopingModuleObj B A (envelopingModule P)).actLeft = P.actLeft :=
  InternalModule.tensorJoinAction_restrictLeft B (braidedOpposite A) _ _
    (toOppositeLeftModule P).mod.one_smul'

theorem fromToEnveloping_right {A B : Mon_ C} (P : Bimod B A) :
    (fromEnvelopingModuleObj B A (envelopingModule P)).actRight = P.actRight := by
  change (β_ P.X A.X).hom ≫
    ((InternalModule.tensorMonoidRight B (braidedOpposite A)).hom ▷ P.X ≫
      InternalModule.tensorJoinAction P.actLeft ((β_ A.X P.X).hom ≫ P.actRight)) = P.actRight
  rw [InternalModule.tensorJoinAction_restrictRight B (braidedOpposite A) _ _ P.one_actLeft,
    ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

theorem toFromEnveloping_action (B A : Mon_ C) (M : Mod_ C (B ⊗ braidedOpposite A).X) :
    (envelopingModule (fromEnvelopingModuleObj B A M)).mod.smul = M.mod.smul := by
  change InternalModule.tensorJoinAction
    (InternalModule.tensorRestrictLeft B (braidedOpposite A) M).mod.smul
    ((β_ A.X M.X).hom ≫ (β_ M.X A.X).hom ≫
      (InternalModule.tensorRestrictRight B (braidedOpposite A) M).mod.smul) = M.mod.smul
  rw [← Category.assoc (β_ A.X M.X).hom, SymmetricCategory.symmetry, Category.id_comp]
  exact InternalModule.tensorRestrict_join B (braidedOpposite A) M

end DGAlgebra.InternalBimodule
