import DGAlgebra.ModuleHomClass

/-! Naturality of the cohomology comparison for A-linear Hom. -/

universe u

open CategoryTheory HomologicalComplex Limits
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleHomPostcompCycles (M : LeftModule A) {N N' : LeftModule A}
    (f : N ⟶ N') (n : ℤ) : moduleCycles M N n →ₗ[R] moduleCycles M N' n where
  toFun z := ⟨moduleHomPostcompCochain M f n z.val, by
    apply Subtype.ext
    change δ n (n + 1) (z.val.val.comp (Cochain.ofHom f.hom) (add_zero n)) = 0
    have hz : δ n (n + 1) z.val.val = 0 := congrArg Subtype.val z.property
    rw [δ_comp_ofHom, hz, Cochain.zero_comp]⟩
  map_add' _ _ := Subtype.ext ((moduleHomPostcompCochain M f n).map_add _ _)
  map_smul' r z := Subtype.ext ((moduleHomPostcompCochain M f n).map_smul r z.val)

def moduleHomPrecompCycles {M M' : LeftModule A} (f : M' ⟶ M) (N : LeftModule A)
    (n : ℤ) : moduleCycles M N n →ₗ[R] moduleCycles M' N n where
  toFun z := ⟨moduleHomPrecompCochain f N n z.val, by
    apply Subtype.ext
    change δ n (n + 1) ((Cochain.ofHom f.hom).comp z.val.val (zero_add n)) = 0
    have hz : δ n (n + 1) z.val.val = 0 := congrArg Subtype.val z.property
    rw [δ_ofHom_comp, hz, Cochain.comp_zero]⟩
  map_add' _ _ := Subtype.ext ((moduleHomPrecompCochain f N n).map_add _ _)
  map_smul' r z := Subtype.ext ((moduleHomPrecompCochain f N n).map_smul r z.val)

theorem moduleCyclesIso_naturality {M N M' N' : LeftModule A}
    (f : moduleHomComplex M N ⟶ moduleHomComplex M' N') (n : ℤ)
    (c : moduleCycles M N n →ₗ[R] moduleCycles M' N' n)
    (hc : ModuleCat.ofHom (moduleCycles M N n).subtype ≫ f.f n =
      ModuleCat.ofHom c ≫ ModuleCat.ofHom (moduleCycles M' N' n).subtype) :
    (moduleCyclesIso M N n).inv ≫ cyclesMap f n =
      ModuleCat.ofHom c ≫ (moduleCyclesIso M' N' n).inv := by
  apply (cancel_mono ((moduleHomComplex M' N').iCycles n)).1
  simp only [Category.assoc, cyclesMap_i, moduleCyclesIso_inv_iCycles,
    moduleCyclesIso_inv_iCycles_assoc, hc]

theorem moduleCycleClass_naturality {M N M' N' : LeftModule A}
    (f : moduleHomComplex M N ⟶ moduleHomComplex M' N') (n : ℤ)
    (c : moduleCycles M N n →ₗ[R] moduleCycles M' N' n)
    (hc : ModuleCat.ofHom (moduleCycles M N n).subtype ≫ f.f n =
      ModuleCat.ofHom c ≫ ModuleCat.ofHom (moduleCycles M' N' n).subtype) :
    moduleCycleClass M N n ≫ homologyMap f n =
      ModuleCat.ofHom c ≫ moduleCycleClass M' N' n := by
  dsimp only [moduleCycleClass]
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc,
    moduleCyclesIso_naturality f n c hc, Category.assoc]

theorem moduleCocycleToStrictMap_postcomp (M : LeftModule A) {N N' : LeftModule A}
    (f : N ⟶ N') (z : moduleCycles M N 0) :
    moduleCocycleToStrictMap (moduleHomPostcompCycles M f 0 z) =
      moduleCocycleToStrictMap z ≫ f := by
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  rw [moduleCocycleToStrictMap_cochain, Mod_.comp_hom', Cochain.ofHom_comp,
    moduleCocycleToStrictMap_cochain]
  rfl

theorem moduleCocycleToStrictMap_precomp {M M' : LeftModule A} (f : M' ⟶ M)
    (N : LeftModule A) (z : moduleCycles M N 0) :
    moduleCocycleToStrictMap (moduleHomPrecompCycles f N 0 z) =
      f ≫ moduleCocycleToStrictMap z := by
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  rw [moduleCocycleToStrictMap_cochain, Mod_.comp_hom', Cochain.ofHom_comp,
    moduleCocycleToStrictMap_cochain]
  rfl

theorem nativeModuleZeroCohomologyEquivHomotopy_postcomp (M : LeftModule A)
    {N N' : LeftModule A} (f : N ⟶ N') (x : (moduleHomComplex M N).homology 0) :
    nativeModuleZeroCohomologyLinearEquivHomotopy M N'
        (homologyMap (moduleHomPostcomp M f) 0 x) =
      nativeModuleZeroCohomologyLinearEquivHomotopy M N x ≫ (toModuleHomotopy A).map f := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (moduleCycleClass M N 0)).1 inferInstance x
  have h := congrArg (fun k => k z)
    (moduleCycleClass_naturality (moduleHomPostcomp M f) 0 (moduleHomPostcompCycles M f 0) rfl)
  change homologyMap (moduleHomPostcomp M f) 0 (moduleCycleClass M N 0 z) =
    moduleCycleClass M N' 0 (moduleHomPostcompCycles M f 0 z) at h
  rw [h, nativeModuleZeroCohomologyEquivHomotopy_cycleClass,
    nativeModuleZeroCohomologyEquivHomotopy_cycleClass,
    moduleCocycleToStrictMap_postcomp, Functor.map_comp]

theorem nativeModuleZeroCohomologyEquivHomotopy_precomp {M M' : LeftModule A}
    (f : M' ⟶ M) (N : LeftModule A) (x : (moduleHomComplex M N).homology 0) :
    nativeModuleZeroCohomologyLinearEquivHomotopy M' N
        (homologyMap (moduleHomPrecomp f N) 0 x) =
      (toModuleHomotopy A).map f ≫ nativeModuleZeroCohomologyLinearEquivHomotopy M N x := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (moduleCycleClass M N 0)).1 inferInstance x
  have h := congrArg (fun k => k z)
    (moduleCycleClass_naturality (moduleHomPrecomp f N) 0 (moduleHomPrecompCycles f N 0) rfl)
  change homologyMap (moduleHomPrecomp f N) 0 (moduleCycleClass M N 0 z) =
    moduleCycleClass M' N 0 (moduleHomPrecompCycles f N 0 z) at h
  rw [h, nativeModuleZeroCohomologyEquivHomotopy_cycleClass,
    nativeModuleZeroCohomologyEquivHomotopy_cycleClass,
    moduleCocycleToStrictMap_precomp, Functor.map_comp]

end DGAlgebra
