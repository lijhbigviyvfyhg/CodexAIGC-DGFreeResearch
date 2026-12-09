import MaoLuScalarSupport.ModuleRestrictionHomotopy
import MaoLuScalarSupport.ModuleEnrichedHomFunctor

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

@[reassoc]
theorem restrictScalarsHomComplex_inclusion (u : A ⟶ B) (M N : LeftModule B) :
    restrictScalarsHomComplex u M N ≫
      moduleHomComplexInclusion ((restrictScalars u).obj M) ((restrictScalars u).obj N) =
      moduleHomComplexInclusion M N := rfl

def restrictScalarsEnriched (u : A ⟶ B) :
    EnrichedFunctor (Complex.{u,u} R) (LeftModule B) (LeftModule A) where
  obj := (restrictScalars u).obj
  map := restrictScalarsHomComplex u
  map_id M := by
    apply (cancel_mono (moduleHomComplexInclusion ((restrictScalars u).obj M)
      ((restrictScalars u).obj M))).1
    change (moduleEnrichedIdentity M ≫ restrictScalarsHomComplex u M M) ≫ _ =
      moduleEnrichedIdentity ((restrictScalars u).obj M) ≫ _
    rw [Category.assoc, restrictScalarsHomComplex_inclusion,
      moduleEnrichedIdentity_inclusion, moduleEnrichedIdentity_inclusion]
    rfl
  map_comp M N P := by
    apply (cancel_mono (moduleHomComplexInclusion ((restrictScalars u).obj M)
      ((restrictScalars u).obj P))).1
    change (moduleEnrichedComposition M N P ≫ restrictScalarsHomComplex u M P) ≫ _ =
      ((restrictScalarsHomComplex u M N ⊗ₘ restrictScalarsHomComplex u N P) ≫
        moduleEnrichedComposition ((restrictScalars u).obj M) ((restrictScalars u).obj N)
          ((restrictScalars u).obj P)) ≫ _
    simp only [Category.assoc, restrictScalarsHomComplex_inclusion,
      moduleEnrichedComposition_inclusion, ← tensor_comp_assoc]
    rfl

theorem restrictScalarsEnriched_homEquiv (u : A ⟶ B) {M N : LeftModule B} (f : M ⟶ N) :
    moduleEnrichedHomEquiv M N f ≫ (restrictScalarsEnriched u).map M N =
      moduleEnrichedHomEquiv ((restrictScalars u).obj M) ((restrictScalars u).obj N)
        ((restrictScalars u).map f) := by
  apply (cancel_mono (moduleHomComplexInclusion ((restrictScalars u).obj M)
    ((restrictScalars u).obj N))).1
  change (moduleEnrichedHomEquiv M N f ≫ restrictScalarsHomComplex u M N) ≫ _ = _
  rw [Category.assoc, restrictScalarsHomComplex_inclusion,
    moduleEnrichedHomEquiv_inclusion, moduleEnrichedHomEquiv_inclusion]
  rfl

end DGAlgebra
