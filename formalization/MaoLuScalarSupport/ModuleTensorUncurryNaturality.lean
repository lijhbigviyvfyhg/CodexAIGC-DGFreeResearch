import MaoLuScalarSupport.ModuleHomEvaluationNaturality

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleTensorHomAdjunction_homEquiv_symm (M : LeftModule A) {T : Complex.{u,u} R}
    {N : LeftModule A} (g : T ⟶ moduleHomComplex M N) :
    ((moduleTensorHomAdjunction M).homEquiv T N).symm g = moduleTensorUncurry g := by
  rw [moduleTensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

theorem moduleTensorUncurry_precomp (M : LeftModule A) {S T : Complex.{u,u} R}
    {N : LeftModule A} (f : S ⟶ T) (g : T ⟶ moduleHomComplex M N) :
    moduleTensorUncurry (f ≫ g) =
      InternalModule.rightTensorMap (𝟙 M) f ≫ moduleTensorUncurry g := by
  simpa only [moduleTensorHomAdjunction_homEquiv_symm] using
    (moduleTensorHomAdjunction M).homEquiv_naturality_left_symm f g

theorem moduleTensorUncurry_source {M M' N : LeftModule A} (f : M' ⟶ M)
    {T : Complex.{u,u} R} (g : T ⟶ moduleHomComplex M N) :
    moduleTensorUncurry (g ≫ moduleHomPrecomp f N) =
      InternalModule.rightTensorMap f (𝟙 T) ≫ moduleTensorUncurry g := by
  apply Mod_.hom_ext
  change complexLeftUncurry ((g ≫ moduleHomPrecomp f N) ≫ moduleHomComplexInclusion M' N) =
    (f.hom ⊗ₘ 𝟙 T) ≫ complexLeftUncurry (g ≫ moduleHomComplexInclusion M N)
  rw [Category.assoc, moduleHomComplexInclusion_precomp, ← Category.assoc,
    complexLeftUncurry_source, tensorHom_id]

end DGAlgebra
