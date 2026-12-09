import DGAlgebra.ModuleFreeAdjunction
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-! Limits of internal left modules are computed on their underlying objects. -/

universe u v w w'
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section

namespace DGAlgebra.InternalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (A : C) [Mon_Class A] {J : Type w} [Category.{w'} J]
  (F : J ⥤ Mod_ C A) [HasLimit (F ⋙ Mod_.forget A)]

def limitActionCone : Cone (F ⋙ Mod_.forget A) where
  pt := A ⊗ limit (F ⋙ Mod_.forget A)
  π := {
    app := fun j => A ◁ limit.π (F ⋙ Mod_.forget A) j ≫ γ[A,(F.obj j).X]
    naturality := by
      intro j j' f
      dsimp
      rw [Category.id_comp, Category.assoc, IsMod_Hom.smul_hom]
      change A ◁ limit.π (F ⋙ Mod_.forget A) j' ≫ γ[A,(F.obj j').X] =
        A ◁ limit.π (F ⋙ Mod_.forget A) j ≫ A ◁ (F.map f).hom ≫ γ[A,(F.obj j').X]
      have hw : limit.π (F ⋙ Mod_.forget A) j ≫ (F.map f).hom =
          limit.π (F ⋙ Mod_.forget A) j' := limit.w (F ⋙ Mod_.forget A) f
      rw [← whiskerLeft_comp_assoc, hw] }

def limitAction : A ⊗ limit (F ⋙ Mod_.forget A) ⟶ limit (F ⋙ Mod_.forget A) :=
  limit.lift _ (limitActionCone A F)

@[reassoc]
theorem limitAction_π (j : J) :
    limitAction A F ≫ limit.π (F ⋙ Mod_.forget A) j =
      A ◁ limit.π (F ⋙ Mod_.forget A) j ≫ γ[A,(F.obj j).X] :=
  limit.lift_π _ _

def limitModClass : Mod_Class A (limit (F ⋙ Mod_.forget A)) where
  smul := limitAction A F
  one_smul' := by
    change η[A] ▷ limit (F ⋙ Mod_.forget A) ≫ limitAction A F =
      (λ_ (limit (F ⋙ Mod_.forget A))).hom
    apply limit.hom_ext
    intro j
    have hunit : η[A] ▷ (F.obj j).X ≫ γ[A,(F.obj j).X] =
        (λ_ (F.obj j).X).hom := Mod_Class.one_smul (M := A) (F.obj j).X
    rw [Category.assoc, limitAction_π, ← whisker_exchange_assoc]
    change (𝟙_ C) ◁ limit.π (F ⋙ Mod_.forget A) j ≫
      (η[A] ▷ (F.obj j).X ≫ γ[A,(F.obj j).X]) = _
    rw [hunit, leftUnitor_naturality]
  mul_smul' := by
    change μ[A] ▷ limit (F ⋙ Mod_.forget A) ≫ limitAction A F =
      (α_ A A (limit (F ⋙ Mod_.forget A))).hom ≫ A ◁ limitAction A F ≫ limitAction A F
    apply limit.hom_ext
    intro j
    have hmul : μ[A] ▷ (F.obj j).X ≫ γ[A,(F.obj j).X] =
        (α_ A A (F.obj j).X).hom ≫ A ◁ γ[A,(F.obj j).X] ≫ γ[A,(F.obj j).X] :=
      Mod_Class.mul_smul (M := A) (F.obj j).X
    simp only [Category.assoc, limitAction_π]
    rw [← whisker_exchange_assoc]
    change (A ⊗ A) ◁ limit.π (F ⋙ Mod_.forget A) j ≫
      (μ[A] ▷ (F.obj j).X ≫ γ[A,(F.obj j).X]) = _
    rw [hmul]
    have hα : (A ⊗ A) ◁ limit.π (F ⋙ Mod_.forget A) j ≫
        (α_ A A (F.obj j).X).hom =
        (α_ A A (limit (F ⋙ Mod_.forget A))).hom ≫
          A ◁ A ◁ limit.π (F ⋙ Mod_.forget A) j :=
      associator_naturality_right A A (limit.π (F ⋙ Mod_.forget A) j)
    calc
      _ = (α_ A A (limit (F ⋙ Mod_.forget A))).hom ≫
          A ◁ A ◁ limit.π (F ⋙ Mod_.forget A) j ≫
            A ◁ γ[A,(F.obj j).X] ≫ γ[A,(F.obj j).X] := by
        simpa only [Category.assoc] using
          congrArg (fun f => f ≫ A ◁ γ[A,(F.obj j).X] ≫ γ[A,(F.obj j).X]) hα
      _ = _ := by
        have hπ : A ◁ limitAction A F ≫ A ◁ limit.π (F ⋙ Mod_.forget A) j =
            A ◁ (A ◁ limit.π (F ⋙ Mod_.forget A) j ≫ γ[A,(F.obj j).X]) := by
          rw [← whiskerLeft_comp, limitAction_π]
        simpa only [whiskerLeft_comp, Category.assoc] using
          congrArg (fun f => (α_ A A (limit (F ⋙ Mod_.forget A))).hom ≫
            f ≫ γ[A,(F.obj j).X]) hπ.symm

def limitModule : Mod_ C A where
  X := limit (F ⋙ Mod_.forget A)
  mod := limitModClass A F

def limitProjection (j : J) : limitModule A F ⟶ F.obj j :=
  Mod_.Hom.mk' (limit.π (F ⋙ Mod_.forget A) j) (limitAction_π A F j)

def limitModuleCone : Cone F where
  pt := limitModule A F
  π := {
    app := limitProjection A F
    naturality := by
      intro j j' f
      apply Mod_.hom_ext
      change 𝟙 _ ≫ limit.π (F ⋙ Mod_.forget A) j' =
        limit.π (F ⋙ Mod_.forget A) j ≫ (F.map f).hom
      rw [Category.id_comp]
      exact (limit.w (F ⋙ Mod_.forget A) f).symm }

def limitModuleLift (s : Cone F) : s.pt ⟶ limitModule A F :=
  Mod_.Hom.mk' (limit.lift (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCone s)) (by
    change γ[A,s.pt.X] ≫ limit.lift (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCone s) =
      A ◁ limit.lift (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCone s) ≫ limitAction A F
    apply limit.hom_ext
    intro j
    simp only [Category.assoc, limit.lift_π, Functor.mapCone_π_app, Mod_.forget_map,
      limitAction_π]
    rw [← whiskerLeft_comp_assoc, limit.lift_π]
    exact IsMod_Hom.smul_hom (A := A) (f := (s.π.app j).hom))

def limitModuleConeIsLimit : IsLimit (limitModuleCone A F) where
  lift := limitModuleLift A F
  fac s j := by
    apply Mod_.hom_ext
    exact limit.lift_π _ j
  uniq s m hm := by
    apply Mod_.hom_ext
    apply limit.hom_ext
    intro j
    change m.hom ≫ limit.π (F ⋙ Mod_.forget A) j =
      limit.lift (F ⋙ Mod_.forget A) ((Mod_.forget A).mapCone s) ≫
        limit.π (F ⋙ Mod_.forget A) j
    rw [limit.lift_π]
    exact congrArg Mod_.Hom.hom (hm j)

instance hasLimitModule : HasLimit F :=
  ⟨⟨limitModuleCone A F, limitModuleConeIsLimit A F⟩⟩

def forgetMapLimitModuleConeIso :
    (Mod_.forget A).mapCone (limitModuleCone A F) ≅ limit.cone (F ⋙ Mod_.forget A) :=
  Cones.ext (Iso.refl _) (by intro j; simp [limitModuleCone, limitProjection])

instance forget_preservesLimitModule : PreservesLimit F (Mod_.forget A) :=
  preservesLimit_of_preserves_limit_cone (limitModuleConeIsLimit A F)
    (IsLimit.ofIsoLimit (limit.isLimit (F ⋙ Mod_.forget A))
      (forgetMapLimitModuleConeIso A F).symm)

instance hasLimitsOfShapeModule [HasLimitsOfShape J C] : HasLimitsOfShape J (Mod_ C A) where
  has_limit F := hasLimitModule A F

instance forget_preservesLimitsOfShapeModule [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (Mod_.forget A : Mod_ C A ⥤ C) where
  preservesLimit := fun {F} => forget_preservesLimitModule A F

instance hasLimitsOfSizeModule [HasLimitsOfSize.{w',w} C] :
    HasLimitsOfSize.{w',w} (Mod_ C A) where
  has_limits_of_shape := fun J _ => hasLimitsOfShapeModule A (J := J)

instance forget_preservesLimitsOfSizeModule [HasLimitsOfSize.{w',w} C] :
    PreservesLimitsOfSize.{w',w} (Mod_.forget A : Mod_ C A ⥤ C) where
  preservesLimitsOfShape := fun {J} _ => forget_preservesLimitsOfShapeModule A (J := J)

end DGAlgebra.InternalModule
