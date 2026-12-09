import DGAlgebra.ModuleFiber
import DGAlgebra.ModuleFreeCover
import DGAlgebra.ModuleProjectiveCoproduct
import DGAlgebra.ModuleConeDesc

/-! A free-cell step in an unbounded DG-module resolution. -/

universe u
open CategoryTheory HomologicalComplex Limits
open CochainComplex.HomComplex
open CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

def moduleResolutionCellSource (f : M ⟶ N) : LeftModule A := moduleCycleFree A (moduleFiber f)

def moduleResolutionCellAttaching (f : M ⟶ N) : moduleResolutionCellSource f ⟶ M :=
  moduleCycleFreeMap A (moduleFiber f) ≫ moduleFiberProjection f

theorem moduleResolutionCellAttaching_nullHomotopic (f : M ⟶ N) :
    ModuleHomotopic (moduleResolutionCellAttaching f ≫ f) 0 := by
  simpa only [moduleResolutionCellAttaching, Category.assoc, comp_zero] using
    ModuleHomotopic.compLeft (moduleCycleFreeMap A (moduleFiber f))
      (moduleFiber_comp_nullHomotopic f)

def moduleResolutionCellPrimitive (f : M ⟶ N) :
    aLinearCochains (moduleResolutionCellSource f) N (-1) :=
  Classical.choose (moduleResolutionCellAttaching_nullHomotopic f)

theorem moduleResolutionCellPrimitive_δ (f : M ⟶ N) :
    δ (-1) 0 (moduleResolutionCellPrimitive f).val =
      Cochain.ofHom (moduleResolutionCellAttaching f ≫ f).hom := by
  have h := Classical.choose_spec (moduleResolutionCellAttaching_nullHomotopic f)
  simpa only [moduleResolutionCellPrimitive, leftModule_zero_hom, Cochain.ofHom_zero, sub_zero] using h

def moduleResolutionCell (f : M ⟶ N) : LeftModule A := moduleCone (moduleResolutionCellAttaching f)

def moduleResolutionCellInclusion (f : M ⟶ N) : M ⟶ moduleResolutionCell f :=
  moduleConeInr (moduleResolutionCellAttaching f)

def moduleResolutionCellMap (f : M ⟶ N) : moduleResolutionCell f ⟶ N :=
  moduleConeDesc (moduleResolutionCellAttaching f) (moduleResolutionCellPrimitive f) f
    (moduleResolutionCellPrimitive_δ f)

@[simp, reassoc]
theorem moduleResolutionCellInclusion_map (f : M ⟶ N) :
    moduleResolutionCellInclusion f ≫ moduleResolutionCellMap f = f :=
  moduleConeInr_desc _ _ _ _

theorem isKProjective_moduleResolutionCell (f : M ⟶ N) (hM : IsKProjective M) :
    IsKProjective (moduleResolutionCell f) :=
  isKProjective_cone _ (isKProjective_moduleCycleFree A (moduleFiber f)) hM

instance moduleResolutionCellMap_homology_epi (f : M ⟶ N) (n : ℤ)
    [Epi (homologyMap f.hom n)] : Epi (homologyMap (moduleResolutionCellMap f).hom n) := by
  have h := congrArg (fun g : M ⟶ N => homologyMap g.hom n) (moduleResolutionCellInclusion_map f)
  simp only [Mod_.comp_hom', homologyMap_comp] at h
  exact epi_of_epi_fac h

theorem homotopyModuleCohomology_epi_of_homology_epi (f : M ⟶ N) (n : ℤ)
    [Epi (homologyMap f.hom n)] :
    Epi ((homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f)) := by
  let eM := (homotopyModuleCohomologyFactors A n).app M
  let eN := (homotopyModuleCohomologyFactors A n).app N
  have hnat : (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) ≫ eN.hom =
      eM.hom ≫ homologyMap f.hom n :=
    (homotopyModuleCohomologyFactors A n).hom.naturality f
  have hm : (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) =
      eM.hom ≫ homologyMap f.hom n ≫ eN.inv := by
    apply (cancel_mono eN.hom).1
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hnat
  rw [hm]
  infer_instance

def homotopyResolutionCellSequence (f : M ⟶ N) : ShortComplex (ModuleHomotopyCategory A) :=
  ShortComplex.mk ((toModuleHomotopy A).map (moduleResolutionCellAttaching f))
    ((toModuleHomotopy A).map f) (by
      rw [← Functor.map_comp,
        (toModuleHomotopy_map_eq_iff A _ _).2 (moduleResolutionCellAttaching_nullHomotopic f),
        Functor.map_zero])

def homotopyResolutionCellSequenceToFiber (f : M ⟶ N) :
    homotopyResolutionCellSequence f ⟶
      shortComplexOfDistTriangle (homotopyFiberTriangle f) (homotopyFiberTriangle_distinguished f) := by
  refine ShortComplex.Hom.mk ((toModuleHomotopy A).map (moduleCycleFreeMap A (moduleFiber f)))
    (𝟙 _) (𝟙 _) ?_ ?_
  · change (toModuleHomotopy A).map (moduleCycleFreeMap A (moduleFiber f)) ≫
      (toModuleHomotopy A).map (moduleFiberProjection f) =
        (toModuleHomotopy A).map (moduleResolutionCellAttaching f) ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp]
    rfl
  · change 𝟙 _ ≫ (toModuleHomotopy A).map f = (toModuleHomotopy A).map f ≫ 𝟙 _
    simp

theorem homotopyResolutionCellSequence_cohomology_exact (f : M ⟶ N) (n : ℤ) :
    ((homotopyResolutionCellSequence f).map (homotopyModuleCohomology A n)).Exact := by
  let φ := (homotopyModuleCohomology A n).mapShortComplex.map
    (homotopyResolutionCellSequenceToFiber f)
  haveI : Epi φ.τ₁ :=
    homotopyModuleCohomology_epi_of_homology_epi (moduleCycleFreeMap A (moduleFiber f)) n
  haveI : IsIso φ.τ₂ := by
    change IsIso ((homotopyModuleCohomology A n).map (𝟙 _))
    infer_instance
  haveI : Mono φ.τ₃ := by
    change Mono ((homotopyModuleCohomology A n).map (𝟙 _))
    infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
    (homotopyFiberTriangle_cohomology_exact f n)

theorem moduleResolutionCellCohomologyTransitionFactors (f : M ⟶ N) (n : ℤ)
    [Epi (homologyMap f.hom n)] :
    ∃ s : (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj N) ⟶
        (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj (moduleResolutionCell f)),
      (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) ≫ s =
        (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map (moduleResolutionCellInclusion f)) := by
  let S := (homotopyResolutionCellSequence f).map (homotopyModuleCohomology A n)
  have hS : S.Exact := homotopyResolutionCellSequence_cohomology_exact f n
  haveI : Epi S.g := homotopyModuleCohomology_epi_of_homology_epi f n
  have hz : (toModuleHomotopy A).map (moduleResolutionCellAttaching f) ≫
      (toModuleHomotopy A).map (moduleResolutionCellInclusion f) = 0 :=
    comp_distTriang_mor_zero₁₂ (homotopyStandardTriangle (moduleResolutionCellAttaching f))
      (moduleStandardTriangle_distinguished _)
  have hι : S.f ≫ (homotopyModuleCohomology A n).map
      ((toModuleHomotopy A).map (moduleResolutionCellInclusion f)) = 0 := by
    change (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map (moduleResolutionCellAttaching f)) ≫
      (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map (moduleResolutionCellInclusion f)) = 0
    rw [← Functor.map_comp, hz, Functor.map_zero]
  let hc := hS.gIsCokernel
  refine ⟨hc.desc (CokernelCofork.ofπ ((homotopyModuleCohomology A n).map
    ((toModuleHomotopy A).map (moduleResolutionCellInclusion f))) hι), ?_⟩
  exact hc.fac _ WalkingParallelPair.one

theorem moduleResolutionCellCohomologyTransitionSplitting (f : M ⟶ N) (n : ℤ)
    [Epi (homologyMap f.hom n)] :
    ∃ s : (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj N) ⟶
        (homotopyModuleCohomology A n).obj ((toModuleHomotopy A).obj (moduleResolutionCell f)),
      (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f) ≫ s =
          (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map (moduleResolutionCellInclusion f)) ∧
        s ≫ (homotopyModuleCohomology A n).map ((toModuleHomotopy A).map (moduleResolutionCellMap f)) = 𝟙 _ := by
  obtain ⟨s, hs⟩ := moduleResolutionCellCohomologyTransitionFactors f n
  refine ⟨s, hs, ?_⟩
  haveI := homotopyModuleCohomology_epi_of_homology_epi f n
  apply (cancel_epi ((homotopyModuleCohomology A n).map ((toModuleHomotopy A).map f))).1
  rw [← Category.assoc, hs, Category.comp_id, ← Functor.map_comp, ← Functor.map_comp,
    moduleResolutionCellInclusion_map]

end DGAlgebra
