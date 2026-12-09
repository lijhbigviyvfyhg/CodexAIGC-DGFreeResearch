import Mathlib.Algebra.Homology.BifunctorShift

/-! Naturality of the signed tensor/shift comparison. -/

open CategoryTheory Limits

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D]
  [HasZeroMorphisms C₁] [Preadditive C₂] [Preadditive D]
  {K L : CochainComplex C₁ ℤ} (f : K ⟶ L) (S : CochainComplex C₂ ℤ)
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X, (F.obj X).Additive]
  [HasMapBifunctor K S F] [HasMapBifunctor L S F] (n : ℤ)

theorem mapBifunctorShift₂Iso_hom_naturality_left :
    HomologicalComplex.mapBifunctorMap f (𝟙 (S⟦n⟧)) F (ComplexShape.up ℤ) ≫
        (mapBifunctorShift₂Iso L S F n).hom =
      (mapBifunctorShift₂Iso K S F n).hom ≫
        (CategoryTheory.shiftFunctor _ n).map
          (HomologicalComplex.mapBifunctorMap f (𝟙 S) F (ComplexShape.up ℤ)) := by
  have h :
      ((F.mapBifunctorHomologicalComplex _ _).map f).app (S⟦n⟧) ≫
          (mapBifunctorHomologicalComplexShift₂Iso L S F n).hom =
        (mapBifunctorHomologicalComplexShift₂Iso K S F n).hom ≫
          (HomologicalComplex₂.shiftFunctor₂ D n).map
            (((F.mapBifunctorHomologicalComplex _ _).map f).app S) := by
    ext i j
    dsimp
    simp only [Category.comp_id, Category.id_comp]
  dsimp only [mapBifunctorShift₂Iso, Iso.trans_hom, Functor.mapIso_hom,
    HomologicalComplex.mapBifunctorMap, HomologicalComplex₂.total.mapIso]
  simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← Category.assoc, ← HomologicalComplex₂.total.map_comp, h,
    HomologicalComplex₂.total.map_comp, Category.assoc,
    HomologicalComplex₂.totalShift₂Iso_hom_naturality, Category.assoc]

end CochainComplex
