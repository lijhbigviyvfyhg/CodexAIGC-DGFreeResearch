import MaoLuBimoduleBidual.Support.ModuleEnrichedCompositionComponents
import MaoLuBimoduleBidual.Support.ModuleEnrichedIdentityComponents
import MaoLuKoszulEvaluation.Support.EnrichedOrdinaryFunctor
import MaoLuBimoduleBidual.Support.ComplexTensorMapComponents
import MaoLuTensorAction.Support.ModuleDGFunctorToModule

universe u
set_option maxHeartbeats 150000
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def enrichedModuleMapCochain
    (F : EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B))
    (M N : LeftModule A) (n : ℤ) :
    aLinearCochains M N n →ₗ[R] aLinearCochains (F.obj M) (F.obj N) n :=
  ((F.map M N).f n).hom

theorem enrichedModuleMapCochain_ofHom
    (F : EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B))
    {M N : LeftModule A} (f : M ⟶ N) :
    enrichedModuleMapCochain F M N 0 (strictMapToModuleCocycle f).val =
      (strictMapToModuleCocycle ((enrichedOrdinaryFunctor (Complex.{u,u} R) F).map f)).val := by
  have h : moduleEnrichedHomEquiv M N f ≫ F.map M N =
      moduleEnrichedHomEquiv (F.obj M) (F.obj N)
        ((enrichedOrdinaryFunctor (Complex.{u,u} R) F).map f) :=
    enrichedOrdinaryFunctor_homEquiv (Complex.{u,u} R) F f
  have he := congrArg (fun t : 𝟙_ (Complex.{u,u} R) ⟶ moduleHomComplex (F.obj M) (F.obj N) =>
    t.f 0 ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv (1 : R))) h
  change (F.map M N).f 0 ((moduleEnrichedHomEquiv M N f).f 0
      ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv (1 : R))) =
    (moduleEnrichedHomEquiv (F.obj M) (F.obj N)
      ((enrichedOrdinaryFunctor (Complex.{u,u} R) F).map f)).f 0
        ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv (1 : R)) at he
  simpa only [moduleEnrichedHomEquiv_apply_zero, one_smul] using he

theorem enrichedModuleMapCochain_comp
    (F : EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B))
    {M N P : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains M N n) (g : aLinearCochains N P m) (h : n + m = k) :
    enrichedModuleMapCochain F M P k (moduleCochainComp f g h) =
      moduleCochainComp (enrichedModuleMapCochain F M N n f)
        (enrichedModuleMapCochain F N P m g) h := by
  have hc : moduleEnrichedComposition M N P ≫ F.map M P =
      (F.map M N ⊗ₘ F.map N P) ≫ moduleEnrichedComposition (F.obj M) (F.obj N) (F.obj P) :=
    F.map_comp M N P
  have he := congrArg (fun t : moduleHomComplex M N ⊗ moduleHomComplex N P ⟶
      moduleHomComplex (F.obj M) (F.obj P) =>
    t.f k (ιTensorObj (moduleHomComplex M N) (moduleHomComplex N P) n m k h (f ⊗ₜ[R] g))) hc
  change (F.map M P).f k ((moduleEnrichedComposition M N P).f k
      (ιTensorObj (moduleHomComplex M N) (moduleHomComplex N P) n m k h (f ⊗ₜ[R] g))) =
    (moduleEnrichedComposition (F.obj M) (F.obj N) (F.obj P)).f k
      ((F.map M N ⊗ₘ F.map N P).f k
        (ιTensorObj (moduleHomComplex M N) (moduleHomComplex N P) n m k h (f ⊗ₜ[R] g))) at he
  erw [complexTensorMap_apply (R := R) (K := moduleHomComplex M N)
    (K' := moduleHomComplex (F.obj M) (F.obj N)) (L := moduleHomComplex N P)
    (L' := moduleHomComplex (F.obj N) (F.obj P)) (F.map M N) (F.map N P) n m k h f g] at he
  rw [moduleEnrichedComposition_apply, moduleEnrichedComposition_apply] at he
  have hs : (F.map M P).f k ((n * m).negOnePow • moduleCochainComp f g h) =
      (n * m).negOnePow • (F.map M P).f k (moduleCochainComp f g h) :=
    ((F.map M P).f k).hom.toAddMonoidHom.map_zsmul
      (moduleCochainComp f g h) ((n * m).negOnePow : ℤ)
  rw [hs] at he
  have he' := congrArg (fun z : aLinearCochains (F.obj M) (F.obj P) k =>
    (n * m).negOnePow • z) he
  simpa only [smul_smul, Int.units_mul_self, one_smul] using he'

theorem enrichedModuleMapCochain_differential
    (F : EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B))
    {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :
    moduleHomDifferential (F.obj M) (F.obj N) n (n + 1) (enrichedModuleMapCochain F M N n f) =
      enrichedModuleMapCochain F M N (n + 1) (moduleHomDifferential M N n (n + 1) f) := by
  have h := congrArg (fun t : (moduleHomComplex M N).X n ⟶
      (moduleHomComplex (F.obj M) (F.obj N)).X (n + 1) => t f)
    ((F.map M N).comm n (n + 1))
  exact h

def enrichedModuleDGFunctor
    (F : EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B)) :
    ModuleDGFunctorToModule A B where
  toFunctor := enrichedOrdinaryFunctor (Complex.{u,u} R) F
  mapCochain := enrichedModuleMapCochain F
  map_ofHom := enrichedModuleMapCochain_ofHom F
  map_comp := enrichedModuleMapCochain_comp F
  map_differential := enrichedModuleMapCochain_differential F

end DGAlgebra
