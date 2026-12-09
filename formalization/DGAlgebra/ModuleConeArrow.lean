import DGAlgebra.ModuleConeFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.CategoryTheory.Comma.Arrow

/-! The mapping cone as a functor on strict DG-module arrows. -/

universe u

open CategoryTheory
open CochainComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}
  {M₀ N₀ M₁ N₁ M₂ N₂ : LeftModule A}

theorem moduleConeMap_hom (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁)
    (u : M₀ ⟶ M₁) (v : N₀ ⟶ N₁) (w : f₀ ≫ v = u ≫ f₁) :
    (moduleConeMap f₀ f₁ u v w).hom =
      mappingCone.map f₀.hom f₁.hom u.hom v.hom
        (congrArg (fun k : M₀ ⟶ N₁ => k.hom) w) := rfl

theorem moduleConeMap_id (f : M₀ ⟶ N₀) :
    moduleConeMap f f (𝟙 _) (𝟙 _) (by simp) = 𝟙 (moduleCone f) := by
  apply Mod_.hom_ext
  exact mappingCone.map_id f.hom

theorem moduleConeMap_comp (f₀ : M₀ ⟶ N₀) (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂)
    (u₀₁ : M₀ ⟶ M₁) (v₀₁ : N₀ ⟶ N₁) (w₀₁ : f₀ ≫ v₀₁ = u₀₁ ≫ f₁)
    (u₁₂ : M₁ ⟶ M₂) (v₁₂ : N₁ ⟶ N₂) (w₁₂ : f₁ ≫ v₁₂ = u₁₂ ≫ f₂) :
    moduleConeMap f₀ f₂ (u₀₁ ≫ u₁₂) (v₀₁ ≫ v₁₂)
        (by rw [← Category.assoc, w₀₁, Category.assoc, w₁₂, Category.assoc]) =
      moduleConeMap f₀ f₁ u₀₁ v₀₁ w₀₁ ≫ moduleConeMap f₁ f₂ u₁₂ v₁₂ w₁₂ := by
  apply Mod_.hom_ext
  exact mappingCone.map_comp f₀.hom f₁.hom f₂.hom u₀₁.hom v₀₁.hom
    (congrArg (fun k : M₀ ⟶ N₁ => k.hom) w₀₁) u₁₂.hom v₁₂.hom
    (congrArg (fun k : M₁ ⟶ N₂ => k.hom) w₁₂)

def moduleConeArrowFunctor (A : Algebra R) : Arrow (LeftModule A) ⥤ LeftModule A where
  obj f := moduleCone f.hom
  map {f g} φ := moduleConeMap f.hom g.hom φ.left φ.right φ.w.symm
  map_id f := moduleConeMap_id f.hom
  map_comp {f g h} φ ψ := moduleConeMap_comp f.hom g.hom h.hom
    φ.left φ.right φ.w.symm ψ.left ψ.right ψ.w.symm

end DGAlgebra
