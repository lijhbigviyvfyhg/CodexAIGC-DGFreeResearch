import MaoLuRightActions.EndRingTransport
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

namespace MaoLuRightActions
open CategoryTheory
noncomputable section
universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E] [Preadditive E]

def localizationEndEquiv (L : C⥤D) (W : MorphismProperty C) [L.IsLocalization W]
    (F : D⥤E) : End F≃+*End (L⋙F) := by
  let H := (Functor.whiskeringLeft C D E).obj L
  letI : H.Full := Localization.full_whiskeringLeft L W E
  letI : H.Faithful := Localization.faithful_whiskeringLeft L W E
  letI : H.Additive := { map_add := by intros; rfl }
  exact functorEndRingEquiv H F

@[simp] theorem localizationEndEquiv_apply (L : C⥤D) (W : MorphismProperty C) [L.IsLocalization W]
    (F : D⥤E) (τ : End F) : localizationEndEquiv L W F τ=Functor.whiskerLeft L τ := rfl

theorem localizationEndEquiv_lift (L : C⥤D) (W : MorphismProperty C) [L.IsLocalization W]
    (F : D⥤E) (σ : End (L⋙F)) :
    Functor.whiskerLeft L ((localizationEndEquiv L W F).symm σ)=σ :=
  (localizationEndEquiv L W F).apply_symm_apply σ

def evaluationEndRingHom (F : D⥤E) (X : D) : End F→+*End (F.obj X) where
  toFun τ := τ.app X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end
end MaoLuRightActions
