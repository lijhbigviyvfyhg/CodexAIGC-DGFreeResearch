import MaoLuDGSupport.ModuleInjectiveCell

universe u
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

structure ModuleInjectiveResolutionStage (M : LeftModule A) where
  target : LeftModule A
  augmentation : M ⟶ target

def moduleInjectiveResolutionStage (M : LeftModule A) : ℕ → ModuleInjectiveResolutionStage M
  | 0 => ⟨moduleOpcycleCofree M, moduleOpcycleCofreeMap M⟩
  | n + 1 => ⟨moduleInjectiveCell (moduleInjectiveResolutionStage M n).augmentation,
      moduleInjectiveCellAugmentation (moduleInjectiveResolutionStage M n).augmentation⟩

def moduleInjectiveResolutionTransition (M : LeftModule A) (n : ℕ) :
    (moduleInjectiveResolutionStage M (n + 1)).target ⟶ (moduleInjectiveResolutionStage M n).target :=
  moduleInjectiveCellProjection (moduleInjectiveResolutionStage M n).augmentation

theorem moduleInjectiveResolutionTransition_comp (M : LeftModule A) (n : ℕ) :
    ModuleHomotopic ((moduleInjectiveResolutionStage M (n + 1)).augmentation ≫
      moduleInjectiveResolutionTransition M n) (moduleInjectiveResolutionStage M n).augmentation :=
  moduleInjectiveCellAugmentation_projection (moduleInjectiveResolutionStage M n).augmentation

theorem moduleInjectiveResolutionStage_injective (M : LeftModule A) (n : ℕ) :
    IsKInjective (moduleInjectiveResolutionStage M n).target := by
  induction n with
  | zero => exact isKInjective_moduleOpcycleCofree M
  | succ n ih => exact isKInjective_moduleInjectiveCell (moduleInjectiveResolutionStage M n).augmentation ih

instance moduleInjectiveResolutionStage_homology_mono (M : LeftModule A) (n : ℕ) (q : ℤ) :
    Mono (homologyMap (moduleInjectiveResolutionStage M n).augmentation.hom q) := by
  induction n with
  | zero =>
      change Mono (homologyMap (moduleOpcycleCofreeMap M).hom q)
      infer_instance
  | succ n ih =>
      change Mono (homologyMap (moduleInjectiveCellAugmentation
        (moduleInjectiveResolutionStage M n).augmentation).hom q)
      letI : Mono (homologyMap (moduleInjectiveResolutionStage M n).augmentation.hom q) := ih
      infer_instance

theorem moduleInjectiveResolutionTransition_cohomology_splitting (M : LeftModule A) (n : ℕ) (q : ℤ) :
    ∃ s : (homotopyModuleCohomology A q).obj
        ((toModuleHomotopy A).obj (moduleInjectiveResolutionStage M (n + 1)).target) ⟶
          (homotopyModuleCohomology A q).obj ((toModuleHomotopy A).obj M),
      s ≫ (homotopyModuleCohomology A q).map
          ((toModuleHomotopy A).map (moduleInjectiveResolutionStage M n).augmentation) =
        (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map (moduleInjectiveResolutionTransition M n)) ∧
      (homotopyModuleCohomology A q).map
        ((toModuleHomotopy A).map (moduleInjectiveResolutionStage M (n + 1)).augmentation) ≫ s = 𝟙 _ :=
  moduleInjectiveCellCohomologyTransitionSplitting (moduleInjectiveResolutionStage M n).augmentation q

theorem moduleInjectiveResolutionTransition_kills_cohomology_cokernel (M : LeftModule A) (n : ℕ) (q : ℤ)
    {V : ModuleCat.{u} R}
    (x : (homotopyModuleCohomology A q).obj ((toModuleHomotopy A).obj (moduleInjectiveResolutionStage M n).target) ⟶ V)
    (hx : (homotopyModuleCohomology A q).map
      ((toModuleHomotopy A).map (moduleInjectiveResolutionStage M n).augmentation) ≫ x = 0) :
    (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map (moduleInjectiveResolutionTransition M n)) ≫ x = 0 := by
  obtain ⟨s, hs, _⟩ := moduleInjectiveResolutionTransition_cohomology_splitting M n q
  rw [← hs, Category.assoc, hx, comp_zero]

end DGAlgebra
