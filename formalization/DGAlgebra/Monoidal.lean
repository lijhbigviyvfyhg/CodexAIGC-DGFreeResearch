import DGAlgebra.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-! Additivity of the genuine tensor product of unbounded complexes. -/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable (R : Type u) [CommRing R]

instance complexMonoidalPreadditive : MonoidalPreadditive (Complex.{u, u} R) where
  whiskerLeft_zero := by
    intro X Y Z
    apply HomologicalComplex.Hom.ext
    funext j
    apply mapBifunctor.hom_ext (K₁ := X) (K₂ := Y)
      (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
    intro i p h
    change ιMapBifunctor X Y _ _ i p j h ≫
      (mapBifunctorMap (𝟙 X) (0 : Y ⟶ Z) _ _).f j = _
    rw [ι_mapBifunctorMap]
    simp
  zero_whiskerRight := by
    intro X Y Z
    apply HomologicalComplex.Hom.ext
    funext j
    apply mapBifunctor.hom_ext (K₁ := Y) (K₂ := X)
      (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
    intro i p h
    change ιMapBifunctor Y X _ _ i p j h ≫
      (mapBifunctorMap (0 : Y ⟶ Z) (𝟙 X) _ _).f j = _
    rw [ι_mapBifunctorMap]
    simp
  whiskerLeft_add := by
    intro X Y Z f g
    apply HomologicalComplex.Hom.ext
    funext j
    apply mapBifunctor.hom_ext (K₁ := X) (K₂ := Y)
      (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
    intro i p h
    change ιMapBifunctor X Y _ _ i p j h ≫
      (mapBifunctorMap (𝟙 X) (f + g) _ _).f j =
      ιMapBifunctor X Y _ _ i p j h ≫
        ((mapBifunctorMap (𝟙 X) f _ _).f j + (mapBifunctorMap (𝟙 X) g _ _).f j)
    simp [ι_mapBifunctorMap]
  add_whiskerRight := by
    intro X Y Z f g
    apply HomologicalComplex.Hom.ext
    funext j
    apply mapBifunctor.hom_ext (K₁ := Y) (K₂ := X)
      (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
    intro i p h
    change ιMapBifunctor Y X _ _ i p j h ≫
      (mapBifunctorMap (f + g) (𝟙 X) _ _).f j =
      ιMapBifunctor Y X _ _ i p j h ≫
        ((mapBifunctorMap f (𝟙 X) _ _).f j + (mapBifunctorMap g (𝟙 X) _ _).f j)
    simp [ι_mapBifunctorMap]

end DGAlgebra
