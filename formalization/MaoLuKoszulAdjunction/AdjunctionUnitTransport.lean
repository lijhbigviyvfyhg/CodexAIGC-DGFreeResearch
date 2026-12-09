import MaoLuKoszulAdjunction.ProjectiveGeneratorUnits
import MaoLuKoszulAdjunction.RestrictionComparison

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section

theorem adjunction_ofNatIsoRight_unit_app {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G G' : D ⥤ C} (adj : F ⊣ G) (e : G ≅ G') (X : C) :
    (adj.ofNatIsoRight e).unit.app X = adj.unit.app X ≫ e.hom.app (F.obj X) := by
  change adj.homEquiv X (F.obj X) (𝟙 _) ≫ e.hom.app (F.obj X) = _
  rw [adj.homEquiv_id]

theorem adjunction_comp_equivalence_unit_isIso {C D E : Type*}
    [Category C] [Category D] [Category E] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (e : D ≌ E) (X : C) (hX : IsIso (adj.unit.app X)) :
    IsIso ((adj.comp e.toAdjunction).unit.app X) := by
  letI := hX
  rw [Adjunction.comp_unit_app]
  infer_instance

theorem adjunction_counit_obj_isIso {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) (hX : IsIso (adj.unit.app X)) :
    IsIso (adj.counit.app (F.obj X)) := by
  letI := hX
  have he : adj.counit.app (F.obj X) = inv (F.map (adj.unit.app X)) := by
    apply (cancel_epi (F.map (adj.unit.app X))).1
    rw [adj.left_triangle_components,IsIso.hom_inv_id]
    rfl
  rw [he]
  infer_instance

theorem adjunction_counit_isoImage_isIso {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) (Y : D)
    (hX : IsIso (adj.unit.app X)) (e : F.obj X ≅ Y) : IsIso (adj.counit.app Y) :=
  (NatTrans.isIso_app_iff_of_iso adj.counit e).1 (adjunction_counit_obj_isIso adj X hX)

variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem existingDerivedHomUnitOnProjective_isIso (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    (N : LeftModule A) (hN : IsKProjective N) (hη : IsQuasiIso (bidualEvaluation M N)) :
    IsIso ((existingDerivedHomAdjunction M).unit.app ((toDerived A).obj N)) := by
  letI := derivedHomUnitOnProjective_isIso M hM N hN hη
  rw [existingDerivedHomAdjunction,adjunction_ofNatIsoRight_unit_app]
  infer_instance

end
end MaoLuKoszulAdjunction
