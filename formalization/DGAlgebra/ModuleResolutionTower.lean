import DGAlgebra.ModuleResolutionCell
import DGAlgebra.ModuleTelescope

/-! The recursive tower of K-projective free-cell approximations. -/

universe u
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

structure ModuleResolutionStage (N : LeftModule A) where
  source : LeftModule A
  augmentation : source ⟶ N

def moduleResolutionStage (N : LeftModule A) : ℕ → ModuleResolutionStage N
  | 0 => ⟨moduleCycleFree A N, moduleCycleFreeMap A N⟩
  | n + 1 => ⟨moduleResolutionCell (moduleResolutionStage N n).augmentation,
      moduleResolutionCellMap (moduleResolutionStage N n).augmentation⟩

def moduleResolutionTransition (N : LeftModule A) (n : ℕ) :
    (moduleResolutionStage N n).source ⟶ (moduleResolutionStage N (n + 1)).source :=
  moduleResolutionCellInclusion (moduleResolutionStage N n).augmentation

@[simp, reassoc]
theorem moduleResolutionTransition_comp (N : LeftModule A) (n : ℕ) :
    moduleResolutionTransition N n ≫ (moduleResolutionStage N (n + 1)).augmentation =
      (moduleResolutionStage N n).augmentation :=
  moduleResolutionCellInclusion_map (moduleResolutionStage N n).augmentation

theorem moduleResolutionStage_projective (N : LeftModule A) (n : ℕ) :
    IsKProjective (moduleResolutionStage N n).source := by
  induction n with
  | zero => exact isKProjective_moduleCycleFree A N
  | succ n ih => exact isKProjective_moduleResolutionCell (moduleResolutionStage N n).augmentation ih

instance moduleResolutionStage_homology_epi (N : LeftModule A) (n : ℕ) (q : ℤ) :
    Epi (homologyMap (moduleResolutionStage N n).augmentation.hom q) := by
  induction n with
  | zero =>
      change Epi (homologyMap (moduleCycleFreeMap A N).hom q)
      infer_instance
  | succ n ih =>
      change Epi (homologyMap (moduleResolutionCellMap (moduleResolutionStage N n).augmentation).hom q)
      letI : Epi (homologyMap (moduleResolutionStage N n).augmentation.hom q) := ih
      infer_instance

theorem moduleResolutionTransition_cohomology_splitting (N : LeftModule A) (n : ℕ) (q : ℤ) :
    ∃ s : (homotopyModuleCohomology A q).obj ((toModuleHomotopy A).obj N) ⟶
        (homotopyModuleCohomology A q).obj ((toModuleHomotopy A).obj (moduleResolutionStage N (n + 1)).source),
      (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map (moduleResolutionStage N n).augmentation) ≫ s =
          (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map (moduleResolutionTransition N n)) ∧
        s ≫ (homotopyModuleCohomology A q).map
          ((toModuleHomotopy A).map (moduleResolutionStage N (n + 1)).augmentation) = 𝟙 _ :=
  moduleResolutionCellCohomologyTransitionSplitting (moduleResolutionStage N n).augmentation q

theorem moduleResolutionTransition_kills_cohomology_kernel (N : LeftModule A) (n : ℕ) (q : ℤ)
    {V : ModuleCat.{u} R}
    (x : V ⟶ (homotopyModuleCohomology A q).obj ((toModuleHomotopy A).obj (moduleResolutionStage N n).source))
    (hx : x ≫ (homotopyModuleCohomology A q).map
      ((toModuleHomotopy A).map (moduleResolutionStage N n).augmentation) = 0) :
    x ≫ (homotopyModuleCohomology A q).map ((toModuleHomotopy A).map (moduleResolutionTransition N n)) = 0 := by
  obtain ⟨s, hs, _⟩ := moduleResolutionTransition_cohomology_splitting N n q
  rw [← hs, ← Category.assoc, hx, zero_comp]

def moduleResolutionTelescope (N : LeftModule A) : LeftModule A :=
  moduleTelescope (fun n => (moduleResolutionStage N n).source) (moduleResolutionTransition N)

def moduleResolutionTelescopeMap (N : LeftModule A) : moduleResolutionTelescope N ⟶ N :=
  moduleTelescopeMap (fun n => (moduleResolutionStage N n).source) (moduleResolutionTransition N)
    (fun n => (moduleResolutionStage N n).augmentation) (moduleResolutionTransition_comp N)

theorem isKProjective_moduleResolutionTelescope (N : LeftModule A) :
    IsKProjective (moduleResolutionTelescope N) :=
  isKProjective_moduleTelescope _ _ (moduleResolutionStage_projective N)

instance moduleResolutionTelescopeMap_homology_epi (N : LeftModule A) (q : ℤ) :
    Epi (homologyMap (moduleResolutionTelescopeMap N).hom q) := by
  have h := moduleTelescopeι_map (fun n => (moduleResolutionStage N n).source)
    (moduleResolutionTransition N) (fun n => (moduleResolutionStage N n).augmentation)
      (moduleResolutionTransition_comp N) 0
  have hc := congrArg (fun g => homologyMap (Mod_.Hom.hom g) q) h
  simp only [Mod_.comp_hom', homologyMap_comp] at hc
  exact epi_of_epi_fac hc

end DGAlgebra
