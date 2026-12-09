import MaoLuKoszulEvaluation.Support.ModuleDGFunctorEnrichedEquiv
import MaoLuKoszulEvaluation.Support.EnrichedOrdinaryNatTrans
import MaoLuScalarSupport.ModuleEnrichedHomFunctor
import MaoLuTensorAction.Support.ModuleDGNatTrans

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}
  {F G : ModuleDGFunctorToModule A B}

namespace ModuleDGNatTrans

theorem ext_app {α β : ModuleDGNatTrans F G}
    (h : ∀ M, α.toNatTrans.app M = β.toNatTrans.app M) : α = β := by
  have hτ : α.toNatTrans = β.toNatTrans := NatTrans.ext (funext h)
  cases α
  cases β
  cases hτ
  rfl

@[reassoc]
theorem homComplex_naturality (τ : ModuleDGNatTrans F G) (M N : LeftModule A) :
    F.homComplexMap M N ≫ moduleHomPostcomp (F.toFunctor.obj M) (τ.toNatTrans.app N) =
      G.homComplexMap M N ≫ moduleHomPrecomp (τ.toNatTrans.app M) (G.toFunctor.obj N) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  exact τ.naturality f

def toEnriched (τ : ModuleDGNatTrans F G) : EnrichedNatTrans F.toEnriched G.toEnriched :=
  enrichedNatTransOfWhisker (Complex.{u,u} R) τ.toNatTrans.app (by
    intro M N
    rw [moduleEnrichedHomWhiskerLeft, moduleEnrichedHomWhiskerRight]
    exact τ.homComplex_naturality M N)

theorem toEnriched_app (τ : ModuleDGNatTrans F G) (M : LeftModule A) :
    τ.toEnriched.app M = moduleEnrichedHomEquiv (F.toFunctor.obj M) (G.toFunctor.obj M)
      (τ.toNatTrans.app M) := rfl

end ModuleDGNatTrans

def enrichedModuleDGNatTransApp (τ : EnrichedNatTrans F.toEnriched G.toEnriched) (M : LeftModule A) :
    F.toFunctor.obj M ⟶ G.toFunctor.obj M :=
  (moduleEnrichedHomEquiv (F.toFunctor.obj M) (G.toFunctor.obj M)).symm (τ.app M)

theorem enrichedModuleDGNatTrans_cochain (τ : EnrichedNatTrans F.toEnriched G.toEnriched)
    {M N : LeftModule A} {n : ℤ} (f : aLinearCochains M N n) :
    moduleCochainComp (F.map f) (strictMapToModuleCocycle (enrichedModuleDGNatTransApp τ N)).val
        (add_zero n) =
      moduleCochainComp (strictMapToModuleCocycle (enrichedModuleDGNatTransApp τ M)).val
        (G.map f) (zero_add n) := by
  have h : F.homComplexMap M N ≫
      moduleHomPostcomp (F.toFunctor.obj M) (enrichedModuleDGNatTransApp τ N) =
    G.homComplexMap M N ≫ moduleHomPrecomp (enrichedModuleDGNatTransApp τ M) (G.toFunctor.obj N) := by
    simpa only [moduleEnrichedHomWhiskerLeft, moduleEnrichedHomWhiskerRight] using
      enrichedNatTrans_whisker (Complex.{u,u} R) τ M N
  exact congrArg (fun t : moduleHomComplex M N ⟶
    moduleHomComplex (F.toFunctor.obj M) (G.toFunctor.obj N) => t.f n f) h

theorem enrichedModuleDGNatTrans_naturality (τ : EnrichedNatTrans F.toEnriched G.toEnriched)
    {M N : LeftModule A} (f : M ⟶ N) :
    F.toFunctor.map f ≫ enrichedModuleDGNatTransApp τ N =
      enrichedModuleDGNatTransApp τ M ≫ G.toFunctor.map f := by
  have h := enrichedModuleDGNatTrans_cochain τ (strictMapToModuleCocycle f).val
  change moduleCochainComp (F.mapCochain M N 0 (strictMapToModuleCocycle f).val)
      (strictMapToModuleCocycle (enrichedModuleDGNatTransApp τ N)).val (add_zero 0) =
    moduleCochainComp (strictMapToModuleCocycle (enrichedModuleDGNatTransApp τ M)).val
      (G.mapCochain M N 0 (strictMapToModuleCocycle f).val) (zero_add 0) at h
  rw [F.map_ofHom f, G.map_ofHom f] at h
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  rw [Mod_.comp_hom', Mod_.comp_hom', Cochain.ofHom_comp, Cochain.ofHom_comp]
  exact congrArg Subtype.val h

def enrichedModuleDGNatTrans (τ : EnrichedNatTrans F.toEnriched G.toEnriched) : ModuleDGNatTrans F G where
  toNatTrans := {
    app := enrichedModuleDGNatTransApp τ
    naturality := by
      intro M N f
      exact enrichedModuleDGNatTrans_naturality τ f }
  naturality := enrichedModuleDGNatTrans_cochain τ

theorem enrichedModuleDGNatTrans_toEnriched (τ : EnrichedNatTrans F.toEnriched G.toEnriched) :
    (enrichedModuleDGNatTrans τ).toEnriched = τ := by
  apply GradedNatTrans.ext
  funext M
  exact (moduleEnrichedHomEquiv (F.toFunctor.obj M) (G.toFunctor.obj M)).apply_symm_apply (τ.app M)

theorem toEnriched_enrichedModuleDGNatTrans (τ : ModuleDGNatTrans F G) :
    enrichedModuleDGNatTrans τ.toEnriched = τ := by
  apply ModuleDGNatTrans.ext_app
  intro M
  exact (moduleEnrichedHomEquiv (F.toFunctor.obj M) (G.toFunctor.obj M)).symm_apply_apply
    (τ.toNatTrans.app M)

def moduleDGNatTransEnrichedEquiv (F G : ModuleDGFunctorToModule A B) :
    ModuleDGNatTrans F G ≃ EnrichedNatTrans F.toEnriched G.toEnriched where
  toFun := ModuleDGNatTrans.toEnriched
  invFun := enrichedModuleDGNatTrans
  left_inv := toEnriched_enrichedModuleDGNatTrans
  right_inv := enrichedModuleDGNatTrans_toEnriched

end DGAlgebra
