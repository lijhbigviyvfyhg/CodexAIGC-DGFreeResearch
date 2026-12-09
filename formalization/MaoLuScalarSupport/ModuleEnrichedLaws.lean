import MaoLuScalarSupport.ModuleHomEnrichedComposition
import MaoLuScalarSupport.EnrichmentHomMonos
import Mathlib.CategoryTheory.Closed.Enrichment

universe u
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped MonoidalClosed
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

instance moduleEnrichedCategory : EnrichedCategory (Complex.{u,u} R) (LeftModule A) :=
  enrichedCategoryOfHomMonos (V := Complex.{u,u} R) (D := Complex.{u,u} R)
    (fun M : LeftModule A => M.X) moduleHomComplex moduleHomComplexInclusion
    moduleEnrichedIdentity moduleEnrichedComposition moduleEnrichedIdentity_inclusion
    moduleEnrichedComposition_inclusion

@[reassoc]
theorem moduleEnrichedIdentity_comp (M N : LeftModule A) :
    (λ_ (moduleHomComplex M N)).inv ≫ moduleEnrichedIdentity M ▷ _ ≫
      moduleEnrichedComposition M M N = 𝟙 _ :=
  e_id_comp (Complex.{u,u} R) M N

@[reassoc]
theorem moduleEnrichedComposition_id (M N : LeftModule A) :
    (ρ_ (moduleHomComplex M N)).inv ≫ _ ◁ moduleEnrichedIdentity N ≫
      moduleEnrichedComposition M N N = 𝟙 _ :=
  e_comp_id (Complex.{u,u} R) M N

@[reassoc]
theorem moduleEnrichedComposition_assoc (L M N P : LeftModule A) :
    (α_ _ _ _).inv ≫ moduleEnrichedComposition L M N ▷ _ ≫
      moduleEnrichedComposition L N P =
      _ ◁ moduleEnrichedComposition M N P ≫ moduleEnrichedComposition L M P :=
  e_assoc (Complex.{u,u} R) L M N P

end DGAlgebra
