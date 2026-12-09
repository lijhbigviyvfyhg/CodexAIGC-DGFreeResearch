import MaoLuExactModels.OrdinaryShift

namespace MaoLuExactModels
open CategoryTheory
noncomputable section
universe u v u' v'
variable {C : Type u} [Category.{v} C] [HasShift C ℤ]
  {D : Type u'} [Category.{v'} D] [HasShift D ℤ]

def NoNegativeSelfHom (X : C) : Prop :=
  ∀ n : ℤ, n < 0 → Subsingleton (X ⟶ X⟦n⟧)

def CommutativeEnd (X : C) : Prop := ∀ f g : X⟶X, f≫g=g≫f

theorem noNegativeSelfHom_of_iso {X Y : C} (e : X≅Y) (h : NoNegativeSelfHom X) :
    NoNegativeSelfHom Y := by
  intro n hn
  exact ⟨fun f g => (e.homCongr ((shiftFunctor C n).mapIso e)).symm.injective ((h n hn).elim _ _)⟩

theorem commutativeEnd_of_iso {X Y : C} (e : X≅Y) (h : CommutativeEnd X) :
    CommutativeEnd Y := by
  intro f g
  apply (cancel_epi e.hom).mp
  apply (cancel_mono e.inv).mp
  have he := h (e.hom≫f≫e.inv) (e.hom≫g≫e.inv)
  simpa only [Category.assoc,Iso.inv_hom_id_assoc] using he

theorem noNegativeSelfHom_reflect (F : C⥤D) [F.Faithful] [F.CommShift ℤ]
    (X : C) (h : NoNegativeSelfHom (F.obj X)) : NoNegativeSelfHom X := by
  intro n hn
  refine ⟨fun f g => F.map_injective ?_⟩
  exact (cancel_mono ((F.commShiftIso n).hom.app X)).mp ((h n hn).elim _ _)

theorem noNegativeSelfHom_map_equivalence (E : C≌D) [E.functor.CommShift ℤ]
    (X : C) (h : NoNegativeSelfHom X) : NoNegativeSelfHom (E.functor.obj X) := by
  intro n hn
  let s := (E.functor.commShiftIso n).app X
  refine ⟨fun f g => ?_⟩
  obtain ⟨a,ha⟩ := E.functor.map_surjective (f≫s.inv)
  obtain ⟨b,hb⟩ := E.functor.map_surjective (g≫s.inv)
  apply (cancel_mono s.inv).mp
  rw [←ha,←hb,(h n hn).elim a b]

theorem commutativeEnd_reflect (F : C⥤D) [F.Faithful]
    (X : C) (h : CommutativeEnd (F.obj X)) : CommutativeEnd X := by
  intro f g
  apply F.map_injective
  simpa only [Functor.map_comp] using h (F.map f) (F.map g)

theorem commutativeEnd_map_equivalence (E : C≌D) (X : C) (h : CommutativeEnd X) :
    CommutativeEnd (E.functor.obj X) := by
  intro f g
  obtain ⟨a,rfl⟩ := E.functor.map_surjective f
  obtain ⟨b,rfl⟩ := E.functor.map_surjective g
  simpa only [Functor.map_comp] using E.functor.congr_map (h a b)

end
end MaoLuExactModels
