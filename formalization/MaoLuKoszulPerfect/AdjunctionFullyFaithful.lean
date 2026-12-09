import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

namespace MaoLuKoszulPerfect
open CategoryTheory
noncomputable section

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}

theorem homEquiv_map (adj : F ⊣ G) {X Y : C} (f : X ⟶ Y) :
    adj.homEquiv X (F.obj Y) (F.map f) = f ≫ adj.unit.app Y := by
  simpa only [Category.comp_id,adj.homEquiv_id] using adj.homEquiv_naturality_left f (𝟙 (F.obj Y))

/-- The actual left adjoint is bijective on maps into a unit-isomorphism object. -/
theorem adjunction_map_bijective (adj : F ⊣ G) (X Y : C)
    (hY : IsIso (adj.unit.app Y)) : Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  letI := hY
  constructor
  · intro f g hfg
    apply (cancel_mono (adj.unit.app Y)).1
    simpa only [homEquiv_map] using congrArg (adj.homEquiv X (F.obj Y)) hfg
  · intro g
    refine ⟨adj.homEquiv X (F.obj Y) g ≫ inv (adj.unit.app Y),?_⟩
    apply (adj.homEquiv X (F.obj Y)).injective
    rw [homEquiv_map,Category.assoc,IsIso.inv_hom_id,Category.comp_id]

/-- Restriction to an actual full subcategory on which the canonical unit
is invertible has an inverse on every Hom set. -/
def adjunctionRestrictionFullyFaithful (adj : F ⊣ G) (P : ObjectProperty C)
    (hP : ∀ X, P X → IsIso (adj.unit.app X)) : (P.ι ⋙ F).FullyFaithful where
  preimage {X Y} f := by
    change X.obj ⟶ Y.obj
    letI := hP Y.obj Y.property
    exact adj.homEquiv X.obj (F.obj Y.obj) f ≫ inv (adj.unit.app Y.obj)
  map_preimage {X Y} f := by
    letI := hP Y.obj Y.property
    apply (adj.homEquiv X.obj (F.obj Y.obj)).injective
    change adj.homEquiv X.obj (F.obj Y.obj)
      (F.map (adj.homEquiv X.obj (F.obj Y.obj) f ≫ inv (adj.unit.app Y.obj))) = _
    rw [homEquiv_map,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  preimage_map {X Y} f := by
    letI := hP Y.obj Y.property
    change adj.homEquiv X.obj (F.obj Y.obj) (F.map f) ≫ inv (adj.unit.app Y.obj) = f
    rw [homEquiv_map,Category.assoc,IsIso.hom_inv_id,Category.comp_id]

end
end MaoLuKoszulPerfect



