import MaoLuBimoduleBidual.Support.ModuleDGFunctorEnriched
import MaoLuKoszulEvaluation.Support.EnrichedModuleDGFunctor

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B C : Algebra R}

namespace ModuleDGFunctorToModule

theorem ext_data {F G : ModuleDGFunctorToModule A B}
    (hF : F.toFunctor = G.toFunctor) (hmap : HEq F.mapCochain G.mapCochain) : F = G := by
  cases F
  cases G
  cases hF
  cases hmap
  rfl

theorem toEnriched_ordinary (F : ModuleDGFunctorToModule A B) :
    enrichedOrdinaryFunctor (Complex.{u,u} R) F.toEnriched = F.toFunctor := by
  refine CategoryTheory.Functor.ext (F := enrichedOrdinaryFunctor (Complex.{u,u} R) F.toEnriched)
    (G := F.toFunctor) (fun _ => rfl) ?_
  intro M N f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply (moduleEnrichedHomEquiv (F.toFunctor.obj M) (F.toFunctor.obj N)).injective
  exact (enrichedOrdinaryFunctor_homEquiv (Complex.{u,u} R) F.toEnriched f).symm.trans
    (F.toEnriched_homEquiv f)

theorem toEnriched_identity (A : Algebra R) :
    (identity A).toEnriched = EnrichedFunctor.id (Complex.{u,u} R) (LeftModule A) := by
  apply EnrichedFunctor.ext (Complex.{u,u} R) (fun _ => rfl)
  intro M N
  simp only [eqToHom_refl, Category.comp_id]

theorem toEnriched_comp (F : ModuleDGFunctorToModule A B) (G : ModuleDGFunctorToModule B C) :
    (F.comp G).toEnriched = EnrichedFunctor.comp (Complex.{u,u} R) F.toEnriched G.toEnriched := by
  apply EnrichedFunctor.ext (Complex.{u,u} R) (fun _ => rfl)
  intro M N
  simp only [eqToHom_refl, Category.comp_id]

end ModuleDGFunctorToModule

theorem enrichedModuleDGFunctor_toEnriched
    (F : EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B)) :
    (enrichedModuleDGFunctor F).toEnriched = F := by
  apply EnrichedFunctor.ext (Complex.{u,u} R) (fun _ => rfl)
  intro M N
  simp only [eqToHom_refl, Category.comp_id]

theorem toEnriched_enrichedModuleDGFunctor (F : ModuleDGFunctorToModule A B) :
    enrichedModuleDGFunctor F.toEnriched = F := by
  apply ModuleDGFunctorToModule.ext_data F.toEnriched_ordinary
  exact heq_of_eq (by funext M N n; rfl)

def moduleDGFunctorEnrichedEquiv (A B : Algebra R) :
    ModuleDGFunctorToModule A B ≃ EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B) where
  toFun := ModuleDGFunctorToModule.toEnriched
  invFun := enrichedModuleDGFunctor
  left_inv := toEnriched_enrichedModuleDGFunctor
  right_inv := enrichedModuleDGFunctor_toEnriched

end DGAlgebra
