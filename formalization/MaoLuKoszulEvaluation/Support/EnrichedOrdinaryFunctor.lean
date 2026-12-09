import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

universe u v u₁ u₂ v₁ v₂
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable (V : Type u) [Category.{v} V] [MonoidalCategory V]
  {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V D]

def enrichedOrdinaryFunctor (F : EnrichedFunctor V C D) : C ⥤ D where
  obj := F.obj
  map {M N} f := (eHomEquiv V (X := F.obj M) (Y := F.obj N)).symm (eHomEquiv V f ≫ F.map M N)
  map_id M := by
    apply (eHomEquiv V (X := F.obj M) (Y := F.obj M)).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id, F.map_id, eHomEquiv_id]
  map_comp {M N P} f g := by
    apply (eHomEquiv V (X := F.obj M) (Y := F.obj P)).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, eHomEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Category.assoc, F.map_comp, ← tensor_comp_assoc]

@[reassoc]
theorem enrichedOrdinaryFunctor_homEquiv (F : EnrichedFunctor V C D) {M N : C} (f : M ⟶ N) :
    eHomEquiv V f ≫ F.map M N = eHomEquiv V ((enrichedOrdinaryFunctor V F).map f) :=
  ((eHomEquiv V (X := F.obj M) (Y := F.obj N)).apply_symm_apply (eHomEquiv V f ≫ F.map M N)).symm

end DGAlgebra
