import MaoLuScalarSupport.ComplexClosedEvaluation

universe u
open CategoryTheory MonoidalCategory MonoidalClosed
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

instance moduleHomComplexInclusion_mono (M N : LeftModule A) : Mono (moduleHomComplexInclusion M N) :=
  HomologicalComplex.mono_of_mono_f _ (fun _ => inferInstance)

def moduleHomEvaluation (M N : LeftModule A) : InternalModule.rightTensor M (moduleHomComplex M N) ⟶ N :=
  moduleTensorUncurry (𝟙 (moduleHomComplex M N))

theorem moduleHomEvaluation_hom (M N : LeftModule A) :
    (moduleHomEvaluation M N).hom = MonoidalClosed.uncurry (moduleHomComplexInclusion M N) := by
  change complexLeftUncurry (𝟙 _ ≫ moduleHomComplexInclusion M N) = _
  rw [Category.id_comp, complexLeftUncurry_eq_uncurry]

def moduleEnrichedIdentity (M : LeftModule A) : 𝟙_ (Complex.{u,u} R) ⟶ moduleHomComplex M M :=
  moduleTensorCurry (InternalModule.rightTensorUnitIso M).hom

def moduleEnrichedCompositionTranspose (M N P : LeftModule A) :
    InternalModule.rightTensor M (moduleHomComplex M N ⊗ moduleHomComplex N P) ⟶ P :=
  (InternalModule.rightTensorAssocIso M (moduleHomComplex M N) (moduleHomComplex N P)).inv ≫
    (InternalModule.rightTensorFunctor (moduleHomComplex N P)).map (moduleHomEvaluation M N) ≫
      moduleHomEvaluation N P

def moduleEnrichedComposition (M N P : LeftModule A) :
    moduleHomComplex M N ⊗ moduleHomComplex N P ⟶ moduleHomComplex M P :=
  moduleTensorCurry (moduleEnrichedCompositionTranspose M N P)

@[reassoc]
theorem moduleEnrichedIdentity_inclusion (M : LeftModule A) :
    moduleEnrichedIdentity M ≫ moduleHomComplexInclusion M M = MonoidalClosed.id M.X := by
  rw [moduleEnrichedIdentity, moduleTensorCurry_inclusion, complexLeftCurry_eq_curry]
  rfl

@[reassoc]
theorem moduleEnrichedComposition_inclusion (M N P : LeftModule A) :
    moduleEnrichedComposition M N P ≫ moduleHomComplexInclusion M P =
      (moduleHomComplexInclusion M N ⊗ₘ moduleHomComplexInclusion N P) ≫ MonoidalClosed.comp M.X N.X P.X := by
  rw [moduleEnrichedComposition, moduleTensorCurry_inclusion, complexLeftCurry_eq_curry]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, complexComposition_uncurry]
  change (α_ M.X (moduleHomComplex M N) (moduleHomComplex N P)).inv ≫
    ((moduleHomEvaluation M N).hom ⊗ₘ 𝟙 (moduleHomComplex N P)) ≫ (moduleHomEvaluation N P).hom = _
  rw [tensorHom_id, moduleHomEvaluation_hom, moduleHomEvaluation_hom]

end DGAlgebra
