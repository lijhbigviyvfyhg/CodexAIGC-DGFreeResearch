import MaoLuBimoduleBidual.Support.ModuleEnrichedIdentityComponents
import MaoLuTensorAction.Support.ModuleDGFunctorToModule

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

def homComplexMap (M N : LeftModule A) :
    moduleHomComplex M N ⟶ moduleHomComplex (F.toFunctor.obj M) (F.toFunctor.obj N) where
  f n := ModuleCat.ofHom (F.mapCochain M N n)
  comm' n m h := by
    change n + 1 = m at h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change moduleHomDifferential (F.toFunctor.obj M) (F.toFunctor.obj N) n m (F.map f) =
      F.map (moduleHomDifferential M N n m f)
    exact F.map_differential' h f

@[reassoc]
theorem homComplexMap_homEquiv {M N : LeftModule A} (f : M ⟶ N) :
    moduleEnrichedHomEquiv M N f ≫ F.homComplexMap M N =
      moduleEnrichedHomEquiv (F.toFunctor.obj M) (F.toFunctor.obj N) (F.toFunctor.map f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  by_cases hn : n = 0
  · subst n
    apply (cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv).1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change F.map ((moduleEnrichedHomEquiv M N f).f 0
        ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv r)) =
      (moduleEnrichedHomEquiv (F.toFunctor.obj M) (F.toFunctor.obj N) (F.toFunctor.map f)).f 0
        ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv r)
    rw [moduleEnrichedHomEquiv_apply_zero, moduleEnrichedHomEquiv_apply_zero]
    change F.mapCochain M N 0 (r • (strictMapToModuleCocycle f).val) =
      r • (strictMapToModuleCocycle (F.toFunctor.map f)).val
    rw [(F.mapCochain M N 0).map_smul, F.map_ofHom]
  · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R)) n hn).eq_of_src _ _

@[reassoc]
theorem homComplexMap_id (M : LeftModule A) :
    moduleEnrichedIdentity M ≫ F.homComplexMap M M = moduleEnrichedIdentity (F.toFunctor.obj M) := by
  rw [← moduleEnrichedHomEquiv_id, F.homComplexMap_homEquiv, F.toFunctor.map_id, moduleEnrichedHomEquiv_id]

end DGAlgebra.ModuleDGFunctorToModule
