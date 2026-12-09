import MaoLuBimoduleBidual.Support.InternalEnvelopingModuleBimodule

/-! The strict equivalence between bimodules and modules over the enveloping monoid. -/

universe u v
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

def fromToEnvelopingIso {A B : Mon_ C} (P : Bimod B A) :
    (fromEnvelopingModule B A).obj ((toEnvelopingModule B A).obj P) ≅ P :=
  Bimod.isoOfIso (Iso.refl P.X) (by
    change (fromEnvelopingModuleObj B A (envelopingModule P)).actLeft ≫ 𝟙 P.X =
      B.X ◁ 𝟙 P.X ≫ P.actLeft
    rw [fromToEnveloping_left]; monoidal) (by
    change (fromEnvelopingModuleObj B A (envelopingModule P)).actRight ≫ 𝟙 P.X =
      𝟙 P.X ▷ A.X ≫ P.actRight
    rw [fromToEnveloping_right]; monoidal)

def toFromEnvelopingIso (B A : Mon_ C) (M : Mod_ C (B ⊗ braidedOpposite A).X) :
    (toEnvelopingModule B A).obj ((fromEnvelopingModule B A).obj M) ≅ M where
  hom := Mod_.Hom.mk' (𝟙 M.X) (by
    change (envelopingModule (fromEnvelopingModuleObj B A M)).mod.smul ≫ 𝟙 M.X =
      (B.X ⊗ A.X) ◁ 𝟙 M.X ≫ M.mod.smul
    rw [toFromEnveloping_action]; monoidal)
  inv := Mod_.Hom.mk' (𝟙 M.X) (by
    change M.mod.smul ≫ 𝟙 M.X =
      (B.X ⊗ A.X) ◁ 𝟙 M.X ≫ (envelopingModule (fromEnvelopingModuleObj B A M)).mod.smul
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp, toFromEnveloping_action])
  hom_inv_id := Mod_.hom_ext _ _ (Category.id_comp _)
  inv_hom_id := Mod_.hom_ext _ _ (Category.id_comp _)

def envelopingEquivalence (B A : Mon_ C) : Bimod B A ≌ Mod_ C (B ⊗ braidedOpposite A).X where
  functor := toEnvelopingModule B A
  inverse := fromEnvelopingModule B A
  unitIso := NatIso.ofComponents (fun P => (fromToEnvelopingIso P).symm) (by
    intro P Q f
    apply Bimod.hom_ext
    change f.hom ≫ 𝟙 Q.X = 𝟙 P.X ≫ f.hom
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (toFromEnvelopingIso B A) (by
    intro M N f
    apply Mod_.hom_ext
    change f.hom ≫ 𝟙 N.X = 𝟙 M.X ≫ f.hom
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp P := by
    apply Mod_.hom_ext
    change 𝟙 P.X ≫ 𝟙 P.X = 𝟙 P.X
    exact Category.id_comp _

instance toEnvelopingModule_isEquivalence (B A : Mon_ C) :
    (toEnvelopingModule B A).IsEquivalence := (envelopingEquivalence B A).isEquivalence_functor

instance fromEnvelopingModule_isEquivalence (B A : Mon_ C) :
    (fromEnvelopingModule B A).IsEquivalence := (envelopingEquivalence B A).isEquivalence_inverse

end DGAlgebra.InternalBimodule
