import DGAlgebra.ModuleFreeHomotopy
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

universe u
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

theorem baseModule_action (M : LeftModule (baseAlgebra R)) :
    γ[(baseAlgebra R).X,M.X] = (λ_ M.X).hom := by
  have h := Mod_Class.one_smul (M := (baseAlgebra R).X) M.X
  change (𝟙 (𝟙_ (Complex.{u,u} R))) ▷ M.X ≫ γ[(baseAlgebra R).X,M.X] = (λ_ M.X).hom at h
  simpa only [id_whiskerRight, Category.id_comp] using h

theorem baseModule_hom_action {M N : LeftModule (baseAlgebra R)} (f : M.X ⟶ N.X) :
    γ[(baseAlgebra R).X,M.X] ≫ f = (baseAlgebra R).X ◁ f ≫ γ[(baseAlgebra R).X,N.X] := by
  rw [baseModule_action, baseModule_action]
  exact (leftUnitor_naturality f).symm

instance forgetBaseModule_full : (forgetModule (baseAlgebra R)).Full where
  map_surjective f := ⟨Mod_.Hom.mk' f (baseModule_hom_action f), rfl⟩

instance forgetBaseModule_essSurj : (forgetModule (baseAlgebra R)).EssSurj where
  mem_essImage K := ⟨asBaseModule K, ⟨Iso.refl K⟩⟩

instance forgetBaseModule_isEquivalence : (forgetModule (baseAlgebra R)).IsEquivalence := {}

def baseModuleEquivalence : LeftModule (baseAlgebra R) ≌ Complex.{u,u} R :=
  (forgetModule (baseAlgebra R)).asEquivalence

instance freeBaseModule_isEquivalence : (freeModuleFunctor (baseAlgebra R)).IsEquivalence :=
  (freeModuleAdjunction (baseAlgebra R)).isEquivalence_left_of_isEquivalence_right

instance freeBaseModuleHomotopyUnit_app_isIso (K : HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) :
    IsIso ((freeModuleHomotopyUnit (baseAlgebra R)).app K) := by
  rcases K with ⟨K⟩
  change IsIso ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
    ((freeModuleAdjunction (baseAlgebra R)).unit.app K))
  infer_instance

instance freeBaseModuleHomotopyCounit_app_isIso (M : ModuleHomotopyCategory (baseAlgebra R)) :
    IsIso ((freeModuleHomotopyCounit (baseAlgebra R)).app M) := by
  rcases M with ⟨M⟩
  change IsIso ((toModuleHomotopy (baseAlgebra R)).map ((freeModuleAdjunction (baseAlgebra R)).counit.app M))
  infer_instance

def baseModuleHomotopyEquivalence :
    HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ) ≌ ModuleHomotopyCategory (baseAlgebra R) := by
  letI (X : HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) :
      IsIso ((freeModuleHomotopyAdjunction (baseAlgebra R)).unit.app X) :=
    inferInstanceAs (IsIso ((freeModuleHomotopyUnit (baseAlgebra R)).app X))
  letI (X : ModuleHomotopyCategory (baseAlgebra R)) :
      IsIso ((freeModuleHomotopyAdjunction (baseAlgebra R)).counit.app X) :=
    inferInstanceAs (IsIso ((freeModuleHomotopyCounit (baseAlgebra R)).app X))
  exact (freeModuleHomotopyAdjunction (baseAlgebra R)).toEquivalence

instance freeBaseModuleHomotopy_isEquivalence : (freeModuleHomotopyFunctor (baseAlgebra R)).IsEquivalence :=
  baseModuleHomotopyEquivalence.isEquivalence_functor

instance forgetBaseModuleHomotopy_isEquivalence : (forgetModuleHomotopyFunctor (baseAlgebra R)).IsEquivalence :=
  baseModuleHomotopyEquivalence.isEquivalence_inverse

end DGAlgebra
