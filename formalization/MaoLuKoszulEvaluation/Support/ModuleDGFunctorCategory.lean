import MaoLuKoszulEvaluation.Support.ModuleDGNatTransEnriched

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

namespace ModuleDGNatTrans

def identity (F : ModuleDGFunctorToModule A B) : ModuleDGNatTrans F F :=
  enrichedModuleDGNatTrans (EnrichedNatTrans.id F.toEnriched)

def comp {F G H : ModuleDGFunctorToModule A B}
    (α : ModuleDGNatTrans F G) (β : ModuleDGNatTrans G H) : ModuleDGNatTrans F H :=
  enrichedModuleDGNatTrans (EnrichedNatTrans.comp α.toEnriched β.toEnriched)

theorem identity_toEnriched (F : ModuleDGFunctorToModule A B) :
    (identity F).toEnriched = 𝟙 F.toEnriched :=
  enrichedModuleDGNatTrans_toEnriched _

theorem comp_toEnriched {F G H : ModuleDGFunctorToModule A B}
    (α : ModuleDGNatTrans F G) (β : ModuleDGNatTrans G H) :
    (comp α β).toEnriched = EnrichedNatTrans.comp α.toEnriched β.toEnriched :=
  enrichedModuleDGNatTrans_toEnriched _

theorem identity_app (F : ModuleDGFunctorToModule A B) (M : LeftModule A) :
    (identity F).toNatTrans.app M = 𝟙 (F.toFunctor.obj M) := by
  change (moduleEnrichedHomEquiv (F.toFunctor.obj M) (F.toFunctor.obj M)).symm
    (moduleEnrichedIdentity (F.toFunctor.obj M)) = _
  rw [← moduleEnrichedHomEquiv_id, Equiv.symm_apply_apply]

theorem comp_app {F G H : ModuleDGFunctorToModule A B}
    (α : ModuleDGNatTrans F G) (β : ModuleDGNatTrans G H) (M : LeftModule A) :
    (comp α β).toNatTrans.app M = α.toNatTrans.app M ≫ β.toNatTrans.app M := by
  apply (moduleEnrichedHomEquiv (F.toFunctor.obj M) (H.toFunctor.obj M)).injective
  change (moduleEnrichedHomEquiv (F.toFunctor.obj M) (H.toFunctor.obj M))
      ((moduleEnrichedHomEquiv (F.toFunctor.obj M) (H.toFunctor.obj M)).symm
        ((EnrichedNatTrans.comp α.toEnriched β.toEnriched).app M)) = _
  rw [Equiv.apply_symm_apply, EnrichedNatTrans.comp_app, moduleEnrichedHomEquiv_comp,
    unitors_inv_equal]
  rfl

end ModuleDGNatTrans

instance moduleDGFunctorToModule_category (A B : Algebra R) : Category (ModuleDGFunctorToModule A B) where
  Hom := ModuleDGNatTrans
  id := ModuleDGNatTrans.identity
  comp := ModuleDGNatTrans.comp
  id_comp α := by
    apply ModuleDGNatTrans.ext_app
    intro M
    rw [ModuleDGNatTrans.comp_app, ModuleDGNatTrans.identity_app, Category.id_comp]
  comp_id α := by
    apply ModuleDGNatTrans.ext_app
    intro M
    rw [ModuleDGNatTrans.comp_app, ModuleDGNatTrans.identity_app, Category.comp_id]
  assoc α β γ := by
    apply ModuleDGNatTrans.ext_app
    intro M
    simp only [ModuleDGNatTrans.comp_app, Category.assoc]

def moduleDGFunctorEnrichedFunctor (A B : Algebra R) :
    ModuleDGFunctorToModule A B ⥤ EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B) where
  obj := ModuleDGFunctorToModule.toEnriched
  map := ModuleDGNatTrans.toEnriched
  map_id := ModuleDGNatTrans.identity_toEnriched
  map_comp := ModuleDGNatTrans.comp_toEnriched

instance moduleDGFunctorEnrichedFunctor_faithful (A B : Algebra R) :
    (moduleDGFunctorEnrichedFunctor A B).Faithful where
  map_injective := by
    intro F G α β h
    exact (moduleDGNatTransEnrichedEquiv F G).injective h

instance moduleDGFunctorEnrichedFunctor_full (A B : Algebra R) :
    (moduleDGFunctorEnrichedFunctor A B).Full where
  map_surjective f := ⟨enrichedModuleDGNatTrans f, enrichedModuleDGNatTrans_toEnriched f⟩

instance moduleDGFunctorEnrichedFunctor_essSurj (A B : Algebra R) :
    (moduleDGFunctorEnrichedFunctor A B).EssSurj where
  mem_essImage F := ⟨enrichedModuleDGFunctor F, ⟨eqToIso (enrichedModuleDGFunctor_toEnriched F)⟩⟩

instance moduleDGFunctorEnrichedFunctor_isEquivalence (A B : Algebra R) :
    (moduleDGFunctorEnrichedFunctor A B).IsEquivalence := {}

def moduleDGFunctorEnrichedCategoryEquivalence (A B : Algebra R) :
    ModuleDGFunctorToModule A B ≌ EnrichedFunctor (Complex.{u,u} R) (LeftModule A) (LeftModule B) :=
  (moduleDGFunctorEnrichedFunctor A B).asEquivalence

end DGAlgebra
