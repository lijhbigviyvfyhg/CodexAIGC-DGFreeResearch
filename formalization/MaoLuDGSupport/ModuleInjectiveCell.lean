import MaoLuDGSupport.ModuleFiberLift
import MaoLuDGSupport.ModuleCofreeCover

universe u
open CategoryTheory HomologicalComplex Limits
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M I : LeftModule A}

def moduleInjectiveCellTarget (f : M ⟶ I) : LeftModule A := moduleOpcycleCofree (moduleCone f)

def moduleInjectiveCellAttaching (f : M ⟶ I) : I ⟶ moduleInjectiveCellTarget f :=
  moduleConeInr f ≫ moduleOpcycleCofreeMap (moduleCone f)

theorem moduleInjectiveCellAttaching_nullHomotopic (f : M ⟶ I) :
    ModuleHomotopic (f ≫ moduleInjectiveCellAttaching f) 0 := by
  simpa only [moduleInjectiveCellAttaching, Category.assoc, zero_comp] using
    (moduleCone_comp_inr_nullHomotopic f).compRight (moduleOpcycleCofreeMap (moduleCone f))

def moduleInjectiveCell (f : M ⟶ I) : LeftModule A := moduleFiber (moduleInjectiveCellAttaching f)

def moduleInjectiveCellProjection (f : M ⟶ I) : moduleInjectiveCell f ⟶ I :=
  moduleFiberProjection (moduleInjectiveCellAttaching f)

def moduleInjectiveCellAugmentation (f : M ⟶ I) : M ⟶ moduleInjectiveCell f :=
  Classical.choose (moduleFiber_homotopyLift (moduleInjectiveCellAttaching f) f
    (moduleInjectiveCellAttaching_nullHomotopic f))

theorem moduleInjectiveCellAugmentation_projection (f : M ⟶ I) :
    ModuleHomotopic (moduleInjectiveCellAugmentation f ≫ moduleInjectiveCellProjection f) f :=
  Classical.choose_spec (moduleFiber_homotopyLift (moduleInjectiveCellAttaching f) f
    (moduleInjectiveCellAttaching_nullHomotopic f))

theorem isKInjective_moduleInjectiveCell (f : M ⟶ I) (hI : IsKInjective I) :
    IsKInjective (moduleInjectiveCell f) :=
  isKInjective_moduleFiber _ hI (isKInjective_moduleOpcycleCofree (moduleCone f))

theorem homotopyModuleCohomology_mono_of_homology_mono (f : M ⟶ I) (n : ℤ)
    [Mono (homologyMap f.hom n)] :
    Mono ((homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f)) := by
  let eM := (homotopyModuleCohomologyFactors A n).app M
  let eI := (homotopyModuleCohomologyFactors A n).app I
  have hnat := (homotopyModuleCohomologyFactors A n).hom.naturality f
  have hm : (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) =
      eM.hom ≫ homologyMap f.hom n ≫ eI.inv := by
    apply (cancel_mono eI.hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hnat
  rw [hm]
  infer_instance

theorem homology_mono_of_homotopyModuleCohomology_mono (f : M ⟶ I) (n : ℤ)
    [Mono ((homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f))] :
    Mono (homologyMap f.hom n) := by
  let eM := (homotopyModuleCohomologyFactors A n).app M
  let eI := (homotopyModuleCohomologyFactors A n).app I
  have hnat := (homotopyModuleCohomologyFactors A n).hom.naturality f
  have hm : homologyMap f.hom n =
      eM.inv ≫ (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) ≫ eI.hom := by
    apply (cancel_epi eM.hom).1
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hnat.symm
  rw [hm]
  infer_instance

def homotopyInjectiveCellSequence (f : M ⟶ I) : ShortComplex (ModuleHomotopyCategory A) :=
  ShortComplex.mk ((toModuleHomotopy A).map f) ((toModuleHomotopy A).map (moduleInjectiveCellAttaching f)) (by
    rw [← Functor.map_comp,
      (toModuleHomotopy_map_eq_iff A _ _).2 (moduleInjectiveCellAttaching_nullHomotopic f), Functor.map_zero])

def homotopyStandardToInjectiveCellSequence (f : M ⟶ I) :
    shortComplexOfDistTriangle (homotopyStandardTriangle f) (moduleStandardTriangle_distinguished f) ⟶
      homotopyInjectiveCellSequence f := by
  refine ShortComplex.Hom.mk (𝟙 _) (𝟙 _)
    ((toModuleHomotopy A).map (moduleOpcycleCofreeMap (moduleCone f))) ?_ ?_
  · simp
    rfl
  · change 𝟙 _ ≫ (toModuleHomotopy A).map (moduleInjectiveCellAttaching f) =
      (toModuleHomotopy A).map (moduleConeInr f) ≫
        (toModuleHomotopy A).map (moduleOpcycleCofreeMap (moduleCone f))
    rw [Category.id_comp, ← Functor.map_comp]
    rfl

theorem homotopyInjectiveCellSequence_cohomology_exact (f : M ⟶ I) (n : ℤ) :
    ((homotopyInjectiveCellSequence f).map (homotopyModuleCohomology A n)).Exact := by
  let H := homotopyModuleCohomology A n
  let φ := H.mapShortComplex.map (homotopyStandardToInjectiveCellSequence f)
  haveI : Epi φ.τ₁ := by
    change Epi (H.map (𝟙 _))
    infer_instance
  haveI : IsIso φ.τ₂ := by
    change IsIso (H.map (𝟙 _))
    infer_instance
  haveI : Mono φ.τ₃ := homotopyModuleCohomology_mono_of_homology_mono
    (moduleOpcycleCofreeMap (moduleCone f)) n
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).1
    (H.map_distinguished_exact (homotopyStandardTriangle f) (moduleStandardTriangle_distinguished f))

instance moduleInjectiveCellAugmentation_homology_mono (f : M ⟶ I) (n : ℤ)
    [Mono (homologyMap f.hom n)] : Mono (homologyMap (moduleInjectiveCellAugmentation f).hom n) := by
  let H := homotopyModuleCohomology A n
  letI := homotopyModuleCohomology_mono_of_homology_mono f n
  have h := congrArg (fun g => H.map g) ((toModuleHomotopy_map_eq_iff A _ _).2
    (moduleInjectiveCellAugmentation_projection f))
  dsimp only at h
  simp only [Functor.map_comp] at h
  letI : Mono (H.map ((toModuleHomotopy A).map (moduleInjectiveCellAugmentation f))) := mono_of_mono_fac h
  exact homology_mono_of_homotopyModuleCohomology_mono _ n

theorem moduleInjectiveCellCohomologyTransitionFactors (f : M ⟶ I) (n : ℤ)
    [Mono (homologyMap f.hom n)] :
    ∃ s : (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj (moduleInjectiveCell f)) ⟶
        (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj M),
      s ≫ (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) =
        (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map (moduleInjectiveCellProjection f)) := by
  let H := homotopyModuleCohomology A n
  let S := (homotopyInjectiveCellSequence f).map H
  have hS : S.Exact := homotopyInjectiveCellSequence_cohomology_exact f n
  haveI : Mono S.f := homotopyModuleCohomology_mono_of_homology_mono f n
  have hz : (toModuleHomotopy A).map (moduleInjectiveCellProjection f) ≫
      (toModuleHomotopy A).map (moduleInjectiveCellAttaching f) = 0 :=
    comp_distTriang_mor_zero₁₂ (homotopyFiberTriangle (moduleInjectiveCellAttaching f))
      (homotopyFiberTriangle_distinguished _)
  have hp : H.map ((toModuleHomotopy A).map (moduleInjectiveCellProjection f)) ≫ S.g = 0 := by
    change H.map ((toModuleHomotopy A).map (moduleInjectiveCellProjection f)) ≫
      H.map ((toModuleHomotopy A).map (moduleInjectiveCellAttaching f)) = 0
    rw [← Functor.map_comp, hz, Functor.map_zero]
  let hc := hS.fIsKernel
  refine ⟨hc.lift (KernelFork.ofι (H.map ((toModuleHomotopy A).map (moduleInjectiveCellProjection f))) hp), ?_⟩
  exact hc.fac _ WalkingParallelPair.zero

theorem moduleInjectiveCellCohomologyTransitionSplitting (f : M ⟶ I) (n : ℤ)
    [Mono (homologyMap f.hom n)] :
    ∃ s : (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj (moduleInjectiveCell f)) ⟶
        (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj M),
      s ≫ (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) =
        (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map (moduleInjectiveCellProjection f)) ∧
      (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map (moduleInjectiveCellAugmentation f)) ≫ s = 𝟙 _ := by
  obtain ⟨s, hs⟩ := moduleInjectiveCellCohomologyTransitionFactors f n
  refine ⟨s, hs, ?_⟩
  letI := homotopyModuleCohomology_mono_of_homology_mono f n
  apply (cancel_mono ((homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f))).1
  rw [Category.assoc, hs, Category.id_comp, ← Functor.map_comp, ← Functor.map_comp,
    (toModuleHomotopy_map_eq_iff A _ _).2 (moduleInjectiveCellAugmentation_projection f)]

end DGAlgebra

