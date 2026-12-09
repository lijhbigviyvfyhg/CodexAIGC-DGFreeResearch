import MaoLuBimoduleBidual.Support.ModuleDGFunctorEnriched

/-! Hom-complex naturality of a DG functor in both variables. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctorToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGFunctorToModule A B)

theorem homComplexMap_postcomp (M : LeftModule A) {N N' : LeftModule A} (f : N ⟶ N') :
    moduleHomPostcomp M f ≫ F.homComplexMap M N' =
      F.homComplexMap M N ≫ moduleHomPostcomp (F.toFunctor.obj M) (F.toFunctor.map f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change aLinearCochains M N n at z
  change F.map (moduleCochainComp z (strictMapToModuleCocycle f).val (add_zero n)) =
    moduleCochainComp (F.map z) (strictMapToModuleCocycle (F.toFunctor.map f)).val (add_zero n)
  exact (F.map_comp z (strictMapToModuleCocycle f).val (add_zero n)).trans
    (congrArg (fun t => moduleCochainComp (F.map z) t (add_zero n)) (F.map_ofHom f))

theorem homComplexMap_precomp {M M' : LeftModule A} (f : M' ⟶ M) (N : LeftModule A) :
    moduleHomPrecomp f N ≫ F.homComplexMap M' N =
      F.homComplexMap M N ≫ moduleHomPrecomp (F.toFunctor.map f) (F.toFunctor.obj N) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change aLinearCochains M N n at z
  change F.map (moduleCochainComp (strictMapToModuleCocycle f).val z (zero_add n)) =
    moduleCochainComp (strictMapToModuleCocycle (F.toFunctor.map f)).val (F.map z) (zero_add n)
  exact (F.map_comp (strictMapToModuleCocycle f).val z (zero_add n)).trans
    (congrArg (fun t => moduleCochainComp t (F.map z) (zero_add n)) (F.map_ofHom f))

end DGAlgebra.ModuleDGFunctorToModule
