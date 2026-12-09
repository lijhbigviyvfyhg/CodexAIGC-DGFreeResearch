import MaoLuScalarSupport.ModuleEnrichedLaws
import Mathlib.CategoryTheory.Closed.Enrichment

universe u
open CategoryTheory MonoidalCategory MonoidalClosed
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleEnrichedHomEquiv (M N : LeftModule A) :
    (M ⟶ N) ≃ (𝟙_ (Complex.{u,u} R) ⟶ moduleHomComplex M N) where
  toFun f := moduleTensorCurry ((InternalModule.rightTensorUnitIso M).hom ≫ f)
  invFun g := (InternalModule.rightTensorUnitIso M).inv ≫ moduleTensorUncurry g
  left_inv f := by
    dsimp only
    rw [moduleTensorUncurry_curry, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  right_inv g := by
    dsimp only
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp, moduleTensorCurry_uncurry]

@[reassoc]
theorem moduleEnrichedHomEquiv_inclusion {M N : LeftModule A} (f : M ⟶ N) :
    moduleEnrichedHomEquiv M N f ≫ moduleHomComplexInclusion M N =
      MonoidalClosed.curry' f.hom := by
  change moduleTensorCurry _ ≫ _ = _
  rw [moduleTensorCurry_inclusion, complexLeftCurry_eq_curry]
  rfl

theorem moduleEnrichedHomEquiv_id (M : LeftModule A) :
    moduleEnrichedHomEquiv M M (𝟙 M) = moduleEnrichedIdentity M := by
  apply (cancel_mono (moduleHomComplexInclusion M M)).1
  rw [moduleEnrichedHomEquiv_inclusion, moduleEnrichedIdentity_inclusion]
  exact MonoidalClosed.curry'_id M.X

theorem moduleEnrichedHomEquiv_comp {M N P : LeftModule A} (f : M ⟶ N) (g : N ⟶ P) :
    moduleEnrichedHomEquiv M P (f ≫ g) =
      (λ_ (𝟙_ (Complex.{u,u} R))).inv ≫
        (moduleEnrichedHomEquiv M N f ⊗ₘ moduleEnrichedHomEquiv N P g) ≫
          moduleEnrichedComposition M N P := by
  apply (cancel_mono (moduleHomComplexInclusion M P)).1
  simp only [Category.assoc, moduleEnrichedHomEquiv_inclusion,
    moduleEnrichedComposition_inclusion, ← tensor_comp_assoc,
    moduleEnrichedHomEquiv_inclusion]
  exact MonoidalClosed.curry'_comp f.hom g.hom

instance moduleEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory (Complex.{u,u} R) (LeftModule A) where
  homEquiv := moduleEnrichedHomEquiv _ _
  homEquiv_id := moduleEnrichedHomEquiv_id
  homEquiv_comp := moduleEnrichedHomEquiv_comp

open scoped MonoidalClosed

def forgetModuleEnriched (A : Algebra R) :
    EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (Complex.{u,u} R) where
  obj M := M.X
  map := moduleHomComplexInclusion
  map_id := moduleEnrichedIdentity_inclusion
  map_comp := moduleEnrichedComposition_inclusion

theorem forgetModuleEnriched_homEquiv {M N : LeftModule A} (f : M ⟶ N) :
    eHomEquiv (Complex.{u,u} R) f ≫ (forgetModuleEnriched A).map M N =
      eHomEquiv (Complex.{u,u} R) f.hom :=
  moduleEnrichedHomEquiv_inclusion f

end DGAlgebra
