import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-! Universal bifunctors from a Kan extension and a fully faithful restriction. -/

universe u₁ u₂ u₃ u₄ u₅ v₁ v₂ v₃ v₄ v₅
open CategoryTheory CategoryTheory.Functor
noncomputable section
namespace DGAlgebra
variable {C₁ : Type u₁} {C₂ : Type u₂} {D₁ : Type u₃} {D₂ : Type u₄} {E : Type u₅}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} D₁]
  [Category.{v₄} D₂] [Category.{v₅} E]

def bifunctorRestriction (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂) (G : D₁ ⥤ D₂ ⥤ E) :
    C₁ ⥤ C₂ ⥤ E :=
  L₁ ⋙ (G ⋙ (Functor.whiskeringLeft C₂ D₂ E).obj L₂)

def uncurryBifunctorRestrictionIso (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂)
    (G : D₁ ⥤ D₂ ⥤ E) :
    Functor.uncurry.obj (bifunctorRestriction L₁ L₂ G) ≅
      L₁.prod L₂ ⋙ Functor.uncurry.obj G :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro ⟨X₁, X₂⟩ ⟨Y₁, Y₂⟩ ⟨f₁, f₂⟩
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    simp only [bifunctorRestriction, Category.comp_id, Category.id_comp]
    rfl)

variable (L₁ : C₁ ⥤ D₁) (L₂ : C₂ ⥤ D₂)
  (F : C₁ ⥤ C₂ ⥤ E) (G : D₁ ⥤ D₂ ⥤ E)
  (η : F ⟶ bifunctorRestriction L₁ L₂ G)
  [((Functor.whiskeringLeft C₂ D₂ E).obj L₂).Full]
  [((Functor.whiskeringLeft C₂ D₂ E).obj L₂).Faithful]
  [(G ⋙ (Functor.whiskeringLeft C₂ D₂ E).obj L₂).IsLeftKanExtension η]

def bifunctorKanHomEquiv (G' : D₁ ⥤ D₂ ⥤ E) :
    (G ⟶ G') ≃ (F ⟶ bifunctorRestriction L₁ L₂ G') :=
  (Functor.FullyFaithful.ofFullyFaithful
    ((Functor.whiskeringRight D₁ (D₂ ⥤ E) (C₂ ⥤ E)).obj
      ((Functor.whiskeringLeft C₂ D₂ E).obj L₂))).homEquiv.trans
    ((G ⋙ (Functor.whiskeringLeft C₂ D₂ E).obj L₂).homEquivOfIsLeftKanExtension η
      (G' ⋙ (Functor.whiskeringLeft C₂ D₂ E).obj L₂))

theorem bifunctorKanHomEquiv_apply (G' : D₁ ⥤ D₂ ⥤ E) (τ : G ⟶ G') :
    bifunctorKanHomEquiv L₁ L₂ F G η G' τ =
      η ≫ whiskerLeft L₁ (whiskerRight τ ((Functor.whiskeringLeft C₂ D₂ E).obj L₂)) :=
  rfl

theorem bifunctorKan_universal (G' : D₁ ⥤ D₂ ⥤ E)
    (β : F ⟶ bifunctorRestriction L₁ L₂ G') :
    ∃! τ : G ⟶ G',
      η ≫ whiskerLeft L₁ (whiskerRight τ ((Functor.whiskeringLeft C₂ D₂ E).obj L₂)) = β := by
  let e := bifunctorKanHomEquiv L₁ L₂ F G η G'
  refine ⟨e.symm β, e.apply_symm_apply β, ?_⟩
  intro τ hτ
  exact e.injective (hτ.trans (e.apply_symm_apply β).symm)

end DGAlgebra
