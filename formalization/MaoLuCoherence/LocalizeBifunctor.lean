import MaoLuDerivedPairs

namespace MaoLuCoherence
open CategoryTheory
noncomputable section
universe u₁ u₂ u₃ v₁ v₂ v₃
variable {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] {D : Type u₃} [Category.{v₃} D]
  (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) (W₃ : MorphismProperty D)
  (F : C₁ ⥤ C₂ ⥤ D)

def targetCurried : C₁ ⥤ C₂ ⥤ W₃.Localization :=
  F ⋙ (Functor.whiskeringRight C₂ D W₃.Localization).obj W₃.Q

def rightInverting
    (hr : ∀ X, W₂.IsInvertedBy ((targetCurried W₃ F).obj X)) :
    C₁ ⥤ W₂.FunctorsInverting W₃.Localization :=
  ObjectProperty.lift _ (targetCurried W₃ F) hr

def rightLocalized
    (hr : ∀ X, W₂.IsInvertedBy ((targetCurried W₃ F).obj X)) :
    C₁ ⥤ W₂.Localization ⥤ W₃.Localization :=
  rightInverting W₂ W₃ F hr ⋙ Localization.Construction.WhiskeringLeftEquivalence.inverse W₂ W₃.Localization

theorem rightLocalized_inverts
    (hr : ∀ X, W₂.IsInvertedBy ((targetCurried W₃ F).obj X))
    (hl : ∀ {X Y} (f : X ⟶ Y), W₁ f → ∀ Z, IsIso (((targetCurried W₃ F).map f).app Z)) :
    W₁.IsInvertedBy (rightLocalized W₂ W₃ F hr) := by
  intro X Y f hf
  let T := targetCurried W₃ F
  let τ := T.map f
  letI (Z : C₂) : IsIso (τ.app Z) := hl f hf Z
  let e : T.obj X ≅ T.obj Y :=
    NatIso.ofComponents (fun Z => asIso (τ.app Z)) (by intro Z Z' g; exact τ.naturality g)
  let e' : (rightInverting W₂ W₃ F hr).obj X ≅ (rightInverting W₂ W₃ F hr).obj Y := {
    hom := (rightInverting W₂ W₃ F hr).map f
    inv := e.inv
    hom_inv_id := by change e.hom ≫ e.inv=𝟙 _; exact e.hom_inv_id
    inv_hom_id := by change e.inv ≫ e.hom=𝟙 _; exact e.inv_hom_id }
  letI : IsIso ((rightInverting W₂ W₃ F hr).map f) := e'.isIso_hom
  change IsIso ((Localization.Construction.WhiskeringLeftEquivalence.inverse W₂ W₃.Localization).map
    ((rightInverting W₂ W₃ F hr).map f))
  infer_instance

def curriedLocalization
    (hr : ∀ X, W₂.IsInvertedBy ((targetCurried W₃ F).obj X))
    (hl : ∀ {X Y} (f : X ⟶ Y), W₁ f → ∀ Z, IsIso (((targetCurried W₃ F).map f).app Z)) :
    W₁.Localization ⥤ W₂.Localization ⥤ W₃.Localization :=
  Localization.Construction.lift (rightLocalized W₂ W₃ F hr) (rightLocalized_inverts W₁ W₂ W₃ F hr hl)

def bifunctorLocalization
    (hr : ∀ X, W₂.IsInvertedBy ((targetCurried W₃ F).obj X))
    (hl : ∀ {X Y} (f : X ⟶ Y), W₁ f → ∀ Z, IsIso (((targetCurried W₃ F).map f).app Z)) :
    W₁.Localization × W₂.Localization ⥤ W₃.Localization :=
  Functor.uncurry.obj (curriedLocalization W₁ W₂ W₃ F hr hl)

theorem bifunctorLocalization_obj
    (hr : ∀ X, W₂.IsInvertedBy ((targetCurried W₃ F).obj X))
    (hl : ∀ {X Y} (f : X ⟶ Y), W₁ f → ∀ Z, IsIso (((targetCurried W₃ F).map f).app Z))
    (X : W₁.Localization) (Y : W₂.Localization) :
    (bifunctorLocalization W₁ W₂ W₃ F hr hl).obj (X,Y)=
      W₃.Q.obj ((F.obj X.as.obj).obj Y.as.obj) := rfl

theorem construction_lift_map (G : C₁ ⥤ D) (hG : W₁.IsInvertedBy G)
    {X Y : C₁} (f : X ⟶ Y) :
    (Localization.Construction.lift G hG).map (W₁.Q.map f)=G.map f := by
  simpa using Functor.congr_hom (Localization.Construction.fac G hG) f

variable (hr : ∀ X, W₂.IsInvertedBy ((targetCurried W₃ F).obj X))
  (hl : ∀ {X Y} (f : X ⟶ Y), W₁ f → ∀ Z,
    IsIso (((targetCurried W₃ F).map f).app Z))

theorem rightLocalized_map_app {X Y : C₁} (f : X ⟶ Y) (Z : C₂) :
    ((rightLocalized W₂ W₃ F hr).map f).app (W₂.Q.obj Z)=
      W₃.Q.map ((F.map f).app Z) := by
  dsimp only [rightLocalized, Functor.comp_map]
  rw [Localization.Construction.WhiskeringLeftEquivalence.inverse_map_app,
    Localization.Construction.NatTransExtension.app_eq]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

theorem curriedLocalization_map_app {X Y : C₁} (f : X ⟶ Y) (Z : C₂) :
    ((curriedLocalization W₁ W₂ W₃ F hr hl).map (W₁.Q.map f)).app (W₂.Q.obj Z)=
      W₃.Q.map ((F.map f).app Z) := by
  change ((Localization.Construction.lift (rightLocalized W₂ W₃ F hr)
    (rightLocalized_inverts W₁ W₂ W₃ F hr hl)).map (W₁.Q.map f)).app (W₂.Q.obj Z)=_
  rw [construction_lift_map]
  exact rightLocalized_map_app W₂ W₃ F hr f Z

theorem curriedLocalization_obj_map (X : C₁) {Y Z : C₂} (g : Y ⟶ Z) :
    ((curriedLocalization W₁ W₂ W₃ F hr hl).obj (W₁.Q.obj X)).map (W₂.Q.map g)=
      W₃.Q.map ((F.obj X).map g) := by
  change (Localization.Construction.lift _ _).map (W₂.Q.map g)=_
  rw [construction_lift_map]
  rfl

theorem bifunctorLocalization_map {X X' : C₁} {Y Y' : C₂}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (bifunctorLocalization W₁ W₂ W₃ F hr hl).map
      (X := (W₁.Q.obj X,W₂.Q.obj Y)) (Y := (W₁.Q.obj X',W₂.Q.obj Y'))
      (W₁.Q.map f,W₂.Q.map g)=
      W₃.Q.map ((F.map f).app Y ≫ (F.obj X').map g) := by
  change ((curriedLocalization W₁ W₂ W₃ F hr hl).map (W₁.Q.map f)).app (W₂.Q.obj Y) ≫
    ((curriedLocalization W₁ W₂ W₃ F hr hl).obj (W₁.Q.obj X')).map (W₂.Q.map g)=_
  rw [curriedLocalization_map_app,curriedLocalization_obj_map,Functor.map_comp]

theorem bifunctorLocalization_fac :
    (W₁.Q.prod W₂.Q) ⋙ bifunctorLocalization W₁ W₂ W₃ F hr hl=
      Functor.uncurry.obj F ⋙ W₃.Q := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨X,Y⟩ ⟨X',Y'⟩ ⟨f,g⟩
  simpa only [Functor.comp_map, Functor.prod_map, eqToHom_refl,
    Category.comp_id,Category.id_comp] using bifunctorLocalization_map W₁ W₂ W₃ F hr hl f g

def curriedLocalizationFactors :
    (((Functor.whiskeringLeft₂ W₃.Localization).obj W₁.Q).obj W₂.Q).obj
      (curriedLocalization W₁ W₂ W₃ F hr hl) ≅ targetCurried W₃ F :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => Iso.refl _)
    (by
      intro Y Z g
      change ((curriedLocalization W₁ W₂ W₃ F hr hl).obj (W₁.Q.obj X)).map (W₂.Q.map g) ≫ 𝟙 _=
        𝟙 _ ≫ W₃.Q.map ((F.obj X).map g)
      simp only [Category.comp_id,Category.id_comp]
      exact curriedLocalization_obj_map W₁ W₂ W₃ F hr hl X g))
    (by
      intro X Y f
      ext Z
      change ((curriedLocalization W₁ W₂ W₃ F hr hl).map (W₁.Q.map f)).app (W₂.Q.obj Z) ≫ 𝟙 _=
        𝟙 _ ≫ W₃.Q.map ((F.map f).app Z)
      simp only [Category.comp_id,Category.id_comp]
      exact curriedLocalization_map_app W₁ W₂ W₃ F hr hl f Z)

instance curriedLocalization_lifting :
    Localization.Lifting₂ W₁.Q W₂.Q W₁ W₂ (targetCurried W₃ F)
      (curriedLocalization W₁ W₂ W₃ F hr hl) where
  iso' := curriedLocalizationFactors W₁ W₂ W₃ F hr hl

def localizationIsoOfGenerators (G H : W₁.Localization ⥤ D)
    (e : ∀ X, G.obj X ≅ H.obj X)
    (he : ∀ {X Y : C₁} (f : X ⟶ Y),
      G.map (W₁.Q.map f) ≫ (e (W₁.Q.obj Y)).hom=
        (e (W₁.Q.obj X)).hom ≫ H.map (W₁.Q.map f)) : G ≅ H :=
  NatIso.ofComponents e (by
    let τ : W₁.Q ⋙ G ⟶ W₁.Q ⋙ H := {
      app X := (e (W₁.Q.obj X)).hom
      naturality _ _ f := he f }
    have hc (X : W₁.Localization) :
        (Localization.Construction.natTransExtension τ).app X=(e X).hom := by
      rcases X with ⟨⟨X⟩⟩
      exact Localization.Construction.NatTransExtension.app_eq τ X
    intro X Y f
    rw [←hc X,←hc Y]
    exact (Localization.Construction.natTransExtension τ).naturality f)

end
end MaoLuCoherence
