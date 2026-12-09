import MaoLuScalarSupport.ModuleEnrichedCategory
import MaoLuScalarSupport.ComplexClosedPrecomp

universe u
open CategoryTheory MonoidalCategory MonoidalClosed
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleTensorHomAdjunction_counit (N L : LeftModule A) :
    (moduleTensorHomAdjunction N).counit.app L = moduleHomEvaluation N L := rfl

@[simp]
theorem moduleRightTensorMap_id (N : LeftModule A) (T : Complex.{u,u} R) :
    InternalModule.rightTensorMap (𝟙 N) (𝟙 T) = 𝟙 (InternalModule.rightTensor N T) :=
  (InternalModule.rightTensorFunctor T).map_id N

@[reassoc]
theorem moduleHomEvaluation_precomp {N N' : LeftModule A} (f : N' ⟶ N) (L : LeftModule A) :
    InternalModule.rightTensorMap (𝟙 N') (moduleHomPrecomp f L) ≫ moduleHomEvaluation N' L =
      InternalModule.rightTensorMap f (𝟙 (moduleHomComplex N L)) ≫ moduleHomEvaluation N L := by
  apply Mod_.hom_ext
  change (𝟙 N'.X ⊗ₘ moduleHomPrecomp f L) ≫ (moduleHomEvaluation N' L).hom =
    (f.hom ⊗ₘ 𝟙 (moduleHomComplex N L)) ≫ (moduleHomEvaluation N L).hom
  rw [id_tensorHom, tensorHom_id, moduleHomEvaluation_hom, moduleHomEvaluation_hom,
    ← MonoidalClosed.uncurry_natural_left, moduleHomComplexInclusion_precomp]
  rw [← complexLeftUncurry_eq_uncurry, complexLeftUncurry_source, complexLeftUncurry_eq_uncurry]

@[reassoc]
theorem moduleHomEvaluation_postcomp (N : LeftModule A) {L L' : LeftModule A} (g : L ⟶ L') :
    InternalModule.rightTensorMap (𝟙 N) (moduleHomPostcomp N g) ≫ moduleHomEvaluation N L' =
      moduleHomEvaluation N L ≫ g := by
  apply Mod_.hom_ext
  change (𝟙 N.X ⊗ₘ moduleHomPostcomp N g) ≫ (moduleHomEvaluation N L').hom =
    (moduleHomEvaluation N L).hom ≫ g.hom
  rw [id_tensorHom, moduleHomEvaluation_hom, moduleHomEvaluation_hom,
    ← MonoidalClosed.uncurry_natural_left, moduleHomComplexInclusion_postcomp]
  exact MonoidalClosed.uncurry_natural_right (moduleHomComplexInclusion N L) g.hom

end DGAlgebra
