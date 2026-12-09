import MaoLuBimoduleBidual.Support.ModuleDGFunctorHomComplexMap
import MaoLuBimoduleBidual.Support.ModuleEnrichedCompositionComponents
import MaoLuBimoduleBidual.Support.ComplexTensorMapComponents

universe u
set_option maxHeartbeats 150000
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

@[reassoc]
theorem homComplexMap_comp (M N P : LeftModule A) :
    moduleEnrichedComposition M N P ≫ F.homComplexMap M P =
      (F.homComplexMap M N ⊗ₘ F.homComplexMap N P) ≫
        moduleEnrichedComposition (F.toFunctor.obj M) (F.toFunctor.obj N) (F.toFunctor.obj P) := by
  apply HomologicalComplex.Hom.ext
  funext k
  apply mapBifunctor.hom_ext (K₁ := moduleHomComplex M N) (K₂ := moduleHomComplex N P)
    (F := curriedTensor (ModuleCat R)) (c := ComplexShape.up ℤ)
  intro n m hnm
  change n + m = k at hnm
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro f g
  change F.map ((moduleEnrichedComposition M N P).f k
      (ιTensorObj (moduleHomComplex M N) (moduleHomComplex N P) n m k hnm (f ⊗ₜ[R] g))) =
    (moduleEnrichedComposition (F.toFunctor.obj M) (F.toFunctor.obj N) (F.toFunctor.obj P)).f k
      ((F.homComplexMap M N ⊗ₘ F.homComplexMap N P).f k
        (ιTensorObj (moduleHomComplex M N) (moduleHomComplex N P) n m k hnm (f ⊗ₜ[R] g)))
  rw [complexTensorMap_apply, moduleEnrichedComposition_apply, moduleEnrichedComposition_apply]
  have hs : F.mapCochain M P k ((n * m).negOnePow • moduleCochainComp f g hnm) =
      (n * m).negOnePow • F.mapCochain M P k (moduleCochainComp f g hnm) :=
    (F.mapCochain M P k).toAddMonoidHom.map_zsmul (moduleCochainComp f g hnm)
      ((n * m).negOnePow : ℤ)
  change F.mapCochain M P k ((n * m).negOnePow • moduleCochainComp f g hnm) = _
  rw [hs, F.map_comp]
  rfl

def toEnriched : EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B) where
  obj := F.toFunctor.obj
  map := F.homComplexMap
  map_id := F.homComplexMap_id
  map_comp := F.homComplexMap_comp

theorem toEnriched_homEquiv {M N : LeftModule A} (f : M ⟶ N) :
    moduleEnrichedHomEquiv M N f ≫ F.toEnriched.map M N =
      moduleEnrichedHomEquiv (F.toFunctor.obj M) (F.toFunctor.obj N) (F.toFunctor.map f) :=
  F.homComplexMap_homEquiv f

theorem toEnriched_map_apply (M N : LeftModule A) (n : ℤ) (f : aLinearCochains M N n) :
    (F.toEnriched.map M N).f n f = F.map f := rfl

end DGAlgebra.ModuleDGFunctorToModule
