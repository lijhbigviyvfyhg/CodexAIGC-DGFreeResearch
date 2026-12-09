import DGAlgebra.ModuleResolutionTower
import DGAlgebra.ModuleCohomologyCoproduct
import DGAlgebra.SplitTelescope
import DGAlgebra.ModuleConeQuasiIso

/-! K-projective resolutions of arbitrary unbounded DG modules. -/

universe u
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

abbrev moduleResolutionSequence (N : LeftModule A) : ℕ → LeftModule A :=
  fun n => (moduleResolutionStage N n).source

def moduleResolutionSequenceAugmentation (N : LeftModule A) :
    moduleSequenceSum (moduleResolutionSequence N) ⟶ N :=
  moduleSequenceDesc (moduleResolutionSequence N) (fun n => (moduleResolutionStage N n).augmentation)

def moduleResolutionSequenceDifferential (N : LeftModule A) :
    moduleSequenceSum (moduleResolutionSequence N) ⟶ moduleSequenceSum (moduleResolutionSequence N) :=
  𝟙 _ - moduleSequenceShift (moduleResolutionSequence N) (moduleResolutionTransition N)

theorem moduleResolutionSequenceDifferential_aug (N : LeftModule A) :
    moduleResolutionSequenceDifferential N ≫ moduleResolutionSequenceAugmentation N = 0 := by
  change (𝟙 _ - moduleSequenceShift (moduleResolutionSequence N) (moduleResolutionTransition N)) ≫
    moduleSequenceDesc (moduleResolutionSequence N) (fun n => (moduleResolutionStage N n).augmentation) = 0
  rw [Preadditive.sub_comp, Category.id_comp,
    moduleSequenceShift_desc _ _ _ (moduleResolutionTransition_comp N), sub_self]

theorem moduleResolutionTelescopeInr_map (N : LeftModule A) :
    moduleConeInr (moduleResolutionSequenceDifferential N) ≫ moduleResolutionTelescopeMap N =
      moduleResolutionSequenceAugmentation N :=
  moduleConeInr_desc _ _ _ _

def moduleResolutionCohomologySplitting (N : LeftModule A) (q : ℤ) :
    ((homotopyConeAugmentationSequence (moduleResolutionSequenceDifferential N)
      (moduleResolutionSequenceAugmentation N) (moduleResolutionSequenceDifferential_aug N)).map
        (homotopyModuleCohomology A q)).Splitting := by
  let P := moduleResolutionSequence N
  let H := homotopyModuleCohomology A q
  let c : Cofan (fun n => H.obj ((toModuleHomotopy A).obj (P n))) :=
    Cofan.mk (H.obj ((toModuleHomotopy A).obj (moduleSequenceSum P)))
      (fun n => H.map ((toModuleHomotopy A).map (moduleSequenceι P n)))
  let hc : IsColimit c := moduleSequenceCohomologyCofanIsColimit A P q
  let a (n : ℕ) := H.map ((toModuleHomotopy A).map (moduleResolutionTransition N n))
  let b (n : ℕ) := H.map ((toModuleHomotopy A).map (moduleResolutionStage N n).augmentation)
  let s (n : ℕ) := Classical.choose (moduleResolutionTransition_cohomology_splitting N n q)
  have h₁ (n : ℕ) : b n ≫ s n = a n :=
    (Classical.choose_spec (moduleResolutionTransition_cohomology_splitting N n q)).1
  have h₂ (n : ℕ) : s n ≫ b (n + 1) = 𝟙 _ :=
    (Classical.choose_spec (moduleResolutionTransition_cohomology_splitting N n q)).2
  let d := H.map ((toModuleHomotopy A).map (moduleResolutionSequenceDifferential N))
  let p := H.map ((toModuleHomotopy A).map (moduleResolutionSequenceAugmentation N))
  have hd (n : ℕ) : c.inj n ≫ d = c.inj n - a n ≫ c.inj (n + 1) := by
    change H.map ((toModuleHomotopy A).map (moduleSequenceι P n)) ≫
      H.map ((toModuleHomotopy A).map (moduleResolutionSequenceDifferential N)) =
      H.map ((toModuleHomotopy A).map (moduleSequenceι P n)) -
        H.map ((toModuleHomotopy A).map (moduleResolutionTransition N n)) ≫
          H.map ((toModuleHomotopy A).map (moduleSequenceι P (n + 1)))
    rw [← Functor.map_comp, ← Functor.map_comp]
    have ht : moduleSequenceι P n ≫ moduleResolutionSequenceDifferential N =
        moduleSequenceι P n - moduleResolutionTransition N n ≫ moduleSequenceι P (n + 1) := by
      change moduleSequenceι P n ≫ (𝟙 _ - moduleSequenceShift P (moduleResolutionTransition N)) = _
      rw [Preadditive.comp_sub, Category.comp_id, moduleSequenceShift_ι]
    rw [ht, Functor.map_sub, Functor.map_sub, Functor.map_comp, Functor.map_comp]
  have hp (n : ℕ) : c.inj n ≫ p = b n := by
    change H.map ((toModuleHomotopy A).map (moduleSequenceι P n)) ≫
      H.map ((toModuleHomotopy A).map (moduleSequenceDesc P
        (fun n => (moduleResolutionStage N n).augmentation))) = _
    rw [← Functor.map_comp, ← Functor.map_comp, moduleSequenceι_desc]
  exact splitTelescopeSplitting a b s h₁ h₂ c hc d hd p hp

theorem moduleResolutionTelescopeMap_quasiIso (N : LeftModule A) :
    IsQuasiIso (moduleResolutionTelescopeMap N) := by
  apply moduleConeMap_quasiIso_of_cohomology_exact (moduleResolutionSequenceDifferential N)
    (moduleResolutionSequenceAugmentation N) (moduleResolutionTelescopeMap N)
      (moduleResolutionTelescopeInr_map N) (moduleResolutionSequenceDifferential_aug N)
  · intro q
    exact (moduleResolutionCohomologySplitting N q).mono_f
  · intro q
    exact (moduleResolutionCohomologySplitting N q).epi_g
  · intro q
    exact (moduleResolutionCohomologySplitting N q).exact

def moduleKProjectiveResolution (N : LeftModule A) : KProjectiveResolution N where
  source := moduleResolutionTelescope N
  map := moduleResolutionTelescopeMap N
  projective := isKProjective_moduleResolutionTelescope N
  quasiIso := moduleResolutionTelescopeMap_quasiIso N

theorem hasEnoughKProjectives (A : Algebra R) : HasEnoughKProjectives A :=
  fun N => ⟨moduleKProjectiveResolution N⟩

end DGAlgebra
