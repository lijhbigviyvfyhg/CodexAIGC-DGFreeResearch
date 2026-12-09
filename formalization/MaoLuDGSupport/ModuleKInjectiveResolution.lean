import MaoLuDGSupport.ModuleInjectiveTower
import MaoLuDGSupport.ModuleCohomologyProduct
import MaoLuDGSupport.SplitCotelescope
import MaoLuDGSupport.ModuleFiberQuasiIso

universe u
open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

abbrev moduleInjectiveResolutionSequence (M : LeftModule A) : ℕ → LeftModule A :=
  fun n => (moduleInjectiveResolutionStage M n).target

def moduleInjectiveResolutionAugmentation (M : LeftModule A) :
    (toModuleHomotopy A).obj M ⟶
      (toModuleHomotopy A).obj (moduleSequenceProduct (moduleInjectiveResolutionSequence M)) :=
  (homotopyModuleProductIsLimit (fun n : ULift.{u} ℕ => moduleInjectiveResolutionSequence M n.down)).lift
    (Fan.mk ((toModuleHomotopy A).obj M)
      (fun n : ULift.{u} ℕ => (toModuleHomotopy A).map (moduleInjectiveResolutionStage M n.down).augmentation))

@[reassoc]
theorem moduleInjectiveResolutionAugmentation_π (M : LeftModule A) (n : ℕ) :
    moduleInjectiveResolutionAugmentation M ≫
        (toModuleHomotopy A).map (moduleSequenceπ (moduleInjectiveResolutionSequence M) n) =
      (toModuleHomotopy A).map (moduleInjectiveResolutionStage M n).augmentation :=
  Fan.IsLimit.lift_proj _
    (homotopyModuleProductIsLimit (fun n : ULift.{u} ℕ => moduleInjectiveResolutionSequence M n.down)) ⟨n⟩

theorem moduleInjectiveResolutionAugmentation_shift (M : LeftModule A) :
    moduleInjectiveResolutionAugmentation M ≫ (toModuleHomotopy A).map
      (moduleInverseSequenceShift (moduleInjectiveResolutionSequence M) (moduleInjectiveResolutionTransition M)) =
        moduleInjectiveResolutionAugmentation M := by
  apply Fan.IsLimit.hom_ext (homotopyModuleProductIsLimit
    (fun n : ULift.{u} ℕ => moduleInjectiveResolutionSequence M n.down))
  intro n
  change (moduleInjectiveResolutionAugmentation M ≫ (toModuleHomotopy A).map
      (moduleInverseSequenceShift (moduleInjectiveResolutionSequence M) (moduleInjectiveResolutionTransition M))) ≫
    (toModuleHomotopy A).map (moduleSequenceπ (moduleInjectiveResolutionSequence M) n.down) =
      moduleInjectiveResolutionAugmentation M ≫
        (toModuleHomotopy A).map (moduleSequenceπ (moduleInjectiveResolutionSequence M) n.down)
  rw [Category.assoc, ← Functor.map_comp, moduleInverseSequenceShift_π, Functor.map_comp,
    ← Category.assoc, moduleInjectiveResolutionAugmentation_π, moduleInjectiveResolutionAugmentation_π,
    ← Functor.map_comp,
    (toModuleHomotopy_map_eq_iff A _ _).2 (moduleInjectiveResolutionTransition_comp M n.down)]

def moduleInjectiveResolutionDifferential (M : LeftModule A) :
    moduleSequenceProduct (moduleInjectiveResolutionSequence M) ⟶
      moduleSequenceProduct (moduleInjectiveResolutionSequence M) :=
  𝟙 _ - moduleInverseSequenceShift (moduleInjectiveResolutionSequence M) (moduleInjectiveResolutionTransition M)

@[reassoc]
theorem moduleInjectiveResolutionDifferential_π (M : LeftModule A) (n : ℕ) :
    moduleInjectiveResolutionDifferential M ≫ moduleSequenceπ (moduleInjectiveResolutionSequence M) n =
      moduleSequenceπ (moduleInjectiveResolutionSequence M) n -
        moduleSequenceπ (moduleInjectiveResolutionSequence M) (n + 1) ≫ moduleInjectiveResolutionTransition M n := by
  rw [moduleInjectiveResolutionDifferential, Preadditive.sub_comp, Category.id_comp,
    moduleInverseSequenceShift_π]

theorem moduleInjectiveResolutionAugmentation_differential (M : LeftModule A) :
    moduleInjectiveResolutionAugmentation M ≫
      (toModuleHomotopy A).map (moduleInjectiveResolutionDifferential M) = 0 := by
  rw [moduleInjectiveResolutionDifferential, Functor.map_sub, CategoryTheory.Functor.map_id,
    Preadditive.comp_sub, Category.comp_id, moduleInjectiveResolutionAugmentation_shift, sub_self]

def moduleInjectiveResolutionCotelescope (M : LeftModule A) : LeftModule A :=
  moduleFiber (moduleInjectiveResolutionDifferential M)

def moduleInjectiveResolutionMap (M : LeftModule A) : M ⟶ moduleInjectiveResolutionCotelescope M :=
  (toModuleHomotopy A).preimage (Classical.choose
    ((homotopyFiberTriangle (moduleInjectiveResolutionDifferential M)).coyoneda_exact₂
      (homotopyFiberTriangle_distinguished _) (moduleInjectiveResolutionAugmentation M)
      (moduleInjectiveResolutionAugmentation_differential M)))

theorem moduleInjectiveResolutionMap_projection (M : LeftModule A) :
    (toModuleHomotopy A).map (moduleInjectiveResolutionMap M) ≫
        (toModuleHomotopy A).map (moduleFiberProjection (moduleInjectiveResolutionDifferential M)) =
      moduleInjectiveResolutionAugmentation M := by
  rw [moduleInjectiveResolutionMap, Functor.map_preimage]
  exact (Classical.choose_spec
    ((homotopyFiberTriangle (moduleInjectiveResolutionDifferential M)).coyoneda_exact₂
      (homotopyFiberTriangle_distinguished _) (moduleInjectiveResolutionAugmentation M)
      (moduleInjectiveResolutionAugmentation_differential M))).symm

theorem isKInjective_moduleInjectiveResolutionCotelescope (M : LeftModule A) :
    IsKInjective (moduleInjectiveResolutionCotelescope M) :=
  isKInjective_moduleFiber _
    (isKInjective_moduleProduct _ (fun n => moduleInjectiveResolutionStage_injective M n.down))
    (isKInjective_moduleProduct _ (fun n => moduleInjectiveResolutionStage_injective M n.down))

def moduleInjectiveResolutionCohomologySplitting (M : LeftModule A) (q : ℤ) :
    ((homotopyFiberAugmentationSequence (moduleInjectiveResolutionDifferential M)
      (moduleInjectiveResolutionAugmentation M) (moduleInjectiveResolutionAugmentation_differential M)).map
        (homotopyModuleCohomology A q)).Splitting := by
  let P := moduleInjectiveResolutionSequence M
  let H := homotopyModuleCohomology A q
  let c : Fan (fun n => H.obj ((toModuleHomotopy A).obj (P n))) :=
    Fan.mk (H.obj ((toModuleHomotopy A).obj (moduleSequenceProduct P)))
      (fun n => H.map ((toModuleHomotopy A).map (moduleSequenceπ P n)))
  let hc : IsLimit c := moduleSequenceCohomologyFanIsLimit A P q
  let a (n : ℕ) := H.map ((toModuleHomotopy A).map (moduleInjectiveResolutionTransition M n))
  let b (n : ℕ) := H.map ((toModuleHomotopy A).map (moduleInjectiveResolutionStage M n).augmentation)
  let s (n : ℕ) := Classical.choose (moduleInjectiveResolutionTransition_cohomology_splitting M n q)
  have h₁ (n : ℕ) : s n ≫ b n = a n :=
    (Classical.choose_spec (moduleInjectiveResolutionTransition_cohomology_splitting M n q)).1
  have h₂ (n : ℕ) : b (n + 1) ≫ s n = 𝟙 _ :=
    (Classical.choose_spec (moduleInjectiveResolutionTransition_cohomology_splitting M n q)).2
  let d := H.map ((toModuleHomotopy A).map (moduleInjectiveResolutionDifferential M))
  let p := H.map (moduleInjectiveResolutionAugmentation M)
  have hd (n : ℕ) : d ≫ c.proj n = c.proj n - c.proj (n + 1) ≫ a n := by
    change H.map ((toModuleHomotopy A).map (moduleInjectiveResolutionDifferential M)) ≫
      H.map ((toModuleHomotopy A).map (moduleSequenceπ P n)) =
      H.map ((toModuleHomotopy A).map (moduleSequenceπ P n)) -
        H.map ((toModuleHomotopy A).map (moduleSequenceπ P (n + 1))) ≫
          H.map ((toModuleHomotopy A).map (moduleInjectiveResolutionTransition M n))
    rw [← Functor.map_comp, ← Functor.map_comp, moduleInjectiveResolutionDifferential_π,
      Functor.map_sub, Functor.map_sub, Functor.map_comp, Functor.map_comp]
  have hp (n : ℕ) : p ≫ c.proj n = b n := by
    change H.map (moduleInjectiveResolutionAugmentation M) ≫
      H.map ((toModuleHomotopy A).map (moduleSequenceπ P n)) = _
    rw [← Functor.map_comp, moduleInjectiveResolutionAugmentation_π]
  have hz : p ≫ d = 0 := by
    change H.map (moduleInjectiveResolutionAugmentation M) ≫
      H.map ((toModuleHomotopy A).map (moduleInjectiveResolutionDifferential M)) = 0
    rw [← Functor.map_comp, moduleInjectiveResolutionAugmentation_differential, Functor.map_zero]
  exact splitCotelescopeSplitting a b s h₁ h₂ c hc d hd p hp hz

theorem moduleInjectiveResolutionMap_quasiIso (M : LeftModule A) :
    IsQuasiIso (moduleInjectiveResolutionMap M) := by
  apply moduleFiberMap_quasiIso_of_cohomology_exact (moduleInjectiveResolutionDifferential M)
    (moduleInjectiveResolutionAugmentation M) (moduleInjectiveResolutionMap M)
      (moduleInjectiveResolutionMap_projection M) (moduleInjectiveResolutionAugmentation_differential M)
  · intro q
    exact (moduleInjectiveResolutionCohomologySplitting M q).epi_g
  · intro q
    exact (moduleInjectiveResolutionCohomologySplitting M q).mono_f
  · intro q
    exact (moduleInjectiveResolutionCohomologySplitting M q).exact

def moduleKInjectiveResolution (M : LeftModule A) : KInjectiveResolution M where
  target := moduleInjectiveResolutionCotelescope M
  map := moduleInjectiveResolutionMap M
  injective := isKInjective_moduleInjectiveResolutionCotelescope M
  quasiIso := moduleInjectiveResolutionMap_quasiIso M

theorem hasEnoughKInjectives (A : Algebra R) : HasEnoughKInjectives A :=
  fun M => ⟨moduleKInjectiveResolution M⟩

end DGAlgebra
