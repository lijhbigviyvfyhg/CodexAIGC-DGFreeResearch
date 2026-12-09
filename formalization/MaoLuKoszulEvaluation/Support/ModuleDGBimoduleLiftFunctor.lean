import MaoLuBimoduleBidual.Support.ModuleDGBimoduleNatTrans
import MaoLuKoszulEvaluation.Support.ModuleDGFunctorCategory

/-! Retaining an extra action is functorial on the category of DG functors. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def moduleDGBimoduleLiftFunctor (A B C : Algebra R) :
    ModuleDGFunctorToModule A B ⥤
      ModuleDGFunctorToModule (envelopingAlgebra A C) (envelopingAlgebra B C) where
  obj F := F.bimoduleLift C
  map τ := τ.bimoduleLift C
  map_id F := by
    apply ModuleDGNatTrans.ext_app
    intro M
    change ((ModuleDGNatTrans.identity F).bimoduleLift C).toNatTrans.app M =
      (ModuleDGNatTrans.identity (F.bimoduleLift C)).toNatTrans.app M
    rw [ModuleDGNatTrans.identity_app]
    apply Mod_.hom_ext
    change ((ModuleDGNatTrans.identity F).toNatTrans.app _).hom = 𝟙 _
    rw [ModuleDGNatTrans.identity_app]
    rfl
  map_comp τ σ := by
    apply ModuleDGNatTrans.ext_app
    intro M
    change ((ModuleDGNatTrans.comp τ σ).bimoduleLift C).toNatTrans.app M =
      (ModuleDGNatTrans.comp (τ.bimoduleLift C) (σ.bimoduleLift C)).toNatTrans.app M
    rw [ModuleDGNatTrans.comp_app]
    apply Mod_.hom_ext
    change ((ModuleDGNatTrans.comp τ σ).toNatTrans.app _).hom =
      (τ.toNatTrans.app _).hom ≫ (σ.toNatTrans.app _).hom
    rw [ModuleDGNatTrans.comp_app]
    rfl

def moduleDGLeftDerivedFunctor (A B : Algebra R) :
    ModuleDGFunctorToModule A B ⥤ HomotopyDerived A ⥤ HomotopyDerived B where
  obj F := F.leftDerived
  map τ := τ.leftDerived
  map_id F := by
    apply NatTrans.ext
    funext M
    change (homotopyToDerived B).map ((toModuleHomotopy B).map
      ((ModuleDGNatTrans.identity F).toNatTrans.app _)) = 𝟙 _
    rw [ModuleDGNatTrans.identity_app, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp τ σ := by
    apply NatTrans.ext
    funext M
    change (homotopyToDerived B).map ((toModuleHomotopy B).map
      ((ModuleDGNatTrans.comp τ σ).toNatTrans.app _)) = _
    rw [ModuleDGNatTrans.comp_app, Functor.map_comp, Functor.map_comp]
    rfl

def moduleDGRightDerivedFunctor (A B : Algebra R) :
    ModuleDGFunctorToModule A B ⥤ HomotopyDerived A ⥤ HomotopyDerived B where
  obj F := F.rightDerived
  map τ := τ.rightDerived
  map_id F := by
    apply NatTrans.ext
    funext M
    change (homotopyToDerived B).map ((toModuleHomotopy B).map
      ((ModuleDGNatTrans.identity F).toNatTrans.app _)) = 𝟙 _
    rw [ModuleDGNatTrans.identity_app, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp τ σ := by
    apply NatTrans.ext
    funext M
    change (homotopyToDerived B).map ((toModuleHomotopy B).map
      ((ModuleDGNatTrans.comp τ σ).toNatTrans.app _)) = _
    rw [ModuleDGNatTrans.comp_app, Functor.map_comp, Functor.map_comp]
    rfl

end DGAlgebra
