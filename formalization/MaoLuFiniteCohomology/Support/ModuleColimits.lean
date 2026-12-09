import MaoLuFiniteCohomology.Support.ModuleColimitAction

universe u v w w'
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
  (A : C) [Mon_Class A] {J : Type w} [Category.{w'} J] [HasColimitsOfShape J C]
  (F : J ⥤ Mod_ C A)

def colimitInclusion (j : J) : F.obj j ⟶ colimitModule A F :=
  Mod_.Hom.mk' (colimit.ι (F ⋙ Mod_.forget A) j) (colimit_ι_action A F j).symm

def colimitModuleCocone : Cocone F where
  pt := colimitModule A F
  ι := {
    app := colimitInclusion A F
    naturality := by
      intro j j' f
      apply Mod_.hom_ext
      change (F.map f).hom ≫ colimit.ι (F ⋙ Mod_.forget A) j' =
        colimit.ι (F ⋙ Mod_.forget A) j ≫ 𝟙 _
      rw [Category.comp_id]
      exact colimit.w (F ⋙ Mod_.forget A) f }

def colimitModuleDesc (s : Cocone F) : colimitModule A F ⟶ s.pt :=
  Mod_.Hom.mk' (colimit.desc (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCocone s)) (by
    change colimitAction A F ≫ colimit.desc (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCocone s) =
      A ◁ colimit.desc (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCocone s) ≫ γ[A,s.pt.X]
    apply (isColimitOfPreserves (tensorLeft A) (colimit.isColimit (F ⋙ Mod_.forget A))).hom_ext
    intro j
    change A ◁ colimit.ι (F ⋙ Mod_.forget A) j ≫
      (colimitAction A F ≫ colimit.desc (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCocone s)) =
        A ◁ colimit.ι (F ⋙ Mod_.forget A) j ≫
          (A ◁ colimit.desc (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCocone s) ≫ γ[A,s.pt.X])
    rw [← Category.assoc, colimit_ι_action, Category.assoc, colimit.ι_desc,
      ← whiskerLeft_comp_assoc, colimit.ι_desc]
    exact IsMod_Hom.smul_hom (A := A) (f := (s.ι.app j).hom))

def colimitModuleCoconeIsColimit : IsColimit (colimitModuleCocone A F) where
  desc := colimitModuleDesc A F
  fac s j := by
    apply Mod_.hom_ext
    exact colimit.ι_desc _ j
  uniq s m hm := by
    apply Mod_.hom_ext
    apply colimit.hom_ext
    intro j
    change colimit.ι (F ⋙ Mod_.forget A) j ≫ m.hom =
      colimit.ι (F ⋙ Mod_.forget A) j ≫
        colimit.desc (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCocone s)
    rw [colimit.ι_desc]
    exact congrArg Mod_.Hom.hom (hm j)

instance hasColimitModule : HasColimit F :=
  ⟨⟨colimitModuleCocone A F, colimitModuleCoconeIsColimit A F⟩⟩

def forgetMapColimitModuleCoconeIso :
    (Mod_.forget A).mapCocone (colimitModuleCocone A F) ≅ colimit.cocone (F ⋙ Mod_.forget A) :=
  Cocones.ext (Iso.refl _) (by intro j; simp [colimitModuleCocone, colimitInclusion])

instance forget_preservesColimitModule : PreservesColimit F (Mod_.forget A) :=
  preservesColimit_of_preserves_colimit_cocone (colimitModuleCoconeIsColimit A F)
    (IsColimit.ofIsoColimit (colimit.isColimit (F ⋙ Mod_.forget A))
      (forgetMapColimitModuleCoconeIso A F).symm)

instance hasColimitsOfShapeModule : HasColimitsOfShape J (Mod_ C A) where
  has_colimit F := hasColimitModule A F

instance forget_preservesColimitsOfShapeModule :
    PreservesColimitsOfShape J (Mod_.forget A : Mod_ C A ⥤ C) where
  preservesColimit := fun {F} => forget_preservesColimitModule A F

instance hasColimitsOfSizeModule [HasColimitsOfSize.{w',w} C] :
    HasColimitsOfSize.{w',w} (Mod_ C A) where
  has_colimits_of_shape := fun J _ => hasColimitsOfShapeModule A (J := J)

instance forget_preservesColimitsOfSizeModule [HasColimitsOfSize.{w',w} C] :
    PreservesColimitsOfSize.{w',w} (Mod_.forget A : Mod_ C A ⥤ C) where
  preservesColimitsOfShape := fun {J} _ => forget_preservesColimitsOfShapeModule A (J := J)

end DGAlgebra.InternalModule

