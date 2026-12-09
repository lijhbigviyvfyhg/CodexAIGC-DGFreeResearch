import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Adjunction.Basic

universe u₁ u₂ v₁ v₂ w
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] (R : Type w) [Ring R] [Linear R C] [Linear R D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj
theorem adjunction_left_linear [G.Linear R] : F.Linear R where
  map_smul f r := by
    apply (adj.homEquiv _ _).injective
    simp only [Adjunction.homEquiv_unit, G.map_smul, Linear.comp_smul]
    erw [← adj.unit.naturality (r • f), ← adj.unit.naturality f, Linear.smul_comp]
    rfl

theorem adjunction_right_linear [F.Linear R] : G.Linear R where
  map_smul f r := by
    apply (adj.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, F.map_smul, Linear.smul_comp]
    erw [adj.counit.naturality (r • f), adj.counit.naturality f, Linear.comp_smul]
    rfl


def adjunctionHomLinearEquiv [G.Additive] [G.Linear R] (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ₗ[R] (X ⟶ G.obj Y) :=
  { adj.homEquiv X Y with
    map_add' := by
      intro f g
      change adj.homEquiv X Y (f + g) = adj.homEquiv X Y f + adj.homEquiv X Y g
      simp only [Adjunction.homEquiv_unit]
      rw [CategoryTheory.Functor.map_add, Preadditive.comp_add]
    map_smul' := by
      intro r f
      change adj.homEquiv X Y (r • f) = r • adj.homEquiv X Y f
      simp only [Adjunction.homEquiv_unit, G.map_smul, Linear.comp_smul] }

omit adj

theorem functor_linear_of_essSurj_comp {E : Type*} [Category E] [Preadditive E] [Linear R E]
    (L : C ⥤ D) (H : D ⥤ E) [L.EssSurj] [L.Linear R] [(L ⋙ H).Linear R] : H.Linear R := by
  rw [Functor.linear_iff]
  intro X r
  let e := L.objObjPreimageIso X
  have hi : H.map (r • 𝟙 (L.obj (L.objPreimage X))) = r • 𝟙 (H.obj (L.obj (L.objPreimage X))) := by
    have hh := (L ⋙ H).map_smul r (𝟙 (L.objPreimage X))
    simpa only [Functor.comp_map, L.map_smul, CategoryTheory.Functor.map_id] using hh
  have he : r • 𝟙 X = e.inv ≫ (r • 𝟙 _) ≫ e.hom := by simp
  rw [he, H.map_comp, H.map_comp, hi]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.id_comp, ← H.map_comp,
    e.inv_hom_id, H.map_id]

end DGAlgebra



