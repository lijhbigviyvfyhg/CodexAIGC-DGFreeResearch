import DGAlgebra.ModuleHomotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Actual A-linear Hom cohomology and its comparison with K(A). -/

universe u

open CategoryTheory CochainComplex HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} (M N : LeftModule A)

abbrev moduleCycles (n : ℤ) := LinearMap.ker (moduleHomDifferential M N n (n + 1))

def moduleBoundaryToCycles (n : ℤ) :
    aLinearCochains M N (n - 1) →ₗ[R] moduleCycles M N n :=
  (moduleHomDifferential M N (n - 1) n).codRestrict _ (by
    intro s
    apply Subtype.ext
    exact δ_δ (n - 1) n (n + 1) s.val)

def moduleBoundaries (n : ℤ) : Submodule R (moduleCycles M N n) :=
  LinearMap.range (moduleBoundaryToCycles M N n)

abbrev ModuleHomCohomology (n : ℤ) := moduleCycles M N n ⧸ moduleBoundaries M N n

/-- Connect the cycles/boundaries quotient to the actual R-module homology object. -/
def moduleHomCohomologyIso (n : ℤ) :
    (moduleHomComplex M N).homology n ≅ ModuleCat.of R (ModuleHomCohomology M N n) := by
  let e := (moduleHomComplex M N).isoSc' (n - 1) n (n + 1) (by simp) (by simp)
  exact (ShortComplex.homologyFunctor (ModuleCat R)).mapIso e ≪≫
    ((moduleHomComplex M N).sc' (n - 1) n (n + 1)).moduleCatHomologyIso

variable {M N}

def strictMapToModuleCocycle (f : M ⟶ N) : moduleCycles M N 0 :=
  ⟨⟨Cochain.ofHom f.hom, isALinear_strictMap f⟩,
    Subtype.ext (δ_ofHom f.hom)⟩

def moduleCocycleToUnderlyingCocycle (z : moduleCycles M N 0) : Cocycle M.X N.X 0 :=
  Cocycle.mk z.val.val 1 rfl (congrArg (fun s : aLinearCochains M N 1 => s.val) z.property)

def moduleCocycleToStrictMap (z : moduleCycles M N 0) : M ⟶ N := by
  let f := Cocycle.homOf (moduleCocycleToUnderlyingCocycle z)
  have hf : IsALinear (M := M) (N := N) (Cochain.ofHom f) := by
    rw [Cocycle.cochain_ofHom_homOf_eq_coe]
    exact z.val.property
  letI : IsMod_Hom A.X f := (isALinear_ofHom_iff f).1 hf
  exact ⟨f⟩

variable (M N)

/-- Strict DG module maps are precisely the A-linear zero cocycles. -/
def strictMapEquivModuleCocycle : (M ⟶ N) ≃+ moduleCycles M N 0 where
  toFun := strictMapToModuleCocycle
  invFun := moduleCocycleToStrictMap
  left_inv f := by
    apply Mod_.hom_ext
    change Cocycle.homOf (Cocycle.ofHom f.hom) = f.hom
    exact Cocycle.homOf_ofHom_eq_self f.hom
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact Cocycle.cochain_ofHom_homOf_eq_coe (moduleCocycleToUnderlyingCocycle z)
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    change Cochain.ofHom (f.hom + g.hom) = _
    exact Cochain.ofHom_add f.hom g.hom

@[simp] theorem moduleCocycleToStrictMap_cochain (z : moduleCycles M N 0) :
    Cochain.ofHom (moduleCocycleToStrictMap z).hom = z.val.val :=
  Cocycle.cochain_ofHom_homOf_eq_coe (moduleCocycleToUnderlyingCocycle z)

/-- Send an A-linear zero cocycle to its class in K(A). -/
def moduleCocycleToHomotopy : moduleCycles M N 0 →+
    ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj N) :=
  (toModuleHomotopy A).mapAddHom.comp (strictMapEquivModuleCocycle M N).symm.toAddMonoidHom

theorem mem_moduleBoundaries_iff (z : moduleCycles M N 0) :
    z ∈ moduleBoundaries M N 0 ↔ ModuleHomotopic (moduleCocycleToStrictMap z) 0 := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h := congrArg (fun w : moduleCycles M N 0 => w.val.val) hs
    change δ (-1) 0 s.val = z.val.val at h
    simpa only [moduleCocycleToStrictMap_cochain, leftModule_zero_hom,
      Cochain.ofHom_zero, sub_zero] using h
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change δ (-1) 0 s.val = z.val.val
    simpa only [moduleCocycleToStrictMap_cochain, leftModule_zero_hom,
      Cochain.ofHom_zero, sub_zero] using hs

theorem moduleCocycleToHomotopy_ker :
    (moduleCocycleToHomotopy M N).ker = (moduleBoundaries M N 0).toAddSubgroup := by
  ext z
  rw [AddMonoidHom.mem_ker]
  change (toModuleHomotopy A).map (moduleCocycleToStrictMap z) = 0 ↔
    z ∈ moduleBoundaries M N 0
  rw [mem_moduleBoundaries_iff, ← (toModuleHomotopy A).map_zero]
  exact toModuleHomotopy_map_eq_iff A _ _

theorem moduleCocycleToHomotopy_surjective :
    Function.Surjective (moduleCocycleToHomotopy M N) := by
  intro f
  obtain ⟨g, hg⟩ := (toModuleHomotopy A).map_surjective f
  refine ⟨strictMapEquivModuleCocycle M N g, ?_⟩
  change (toModuleHomotopy A).map
    ((strictMapEquivModuleCocycle M N).symm (strictMapEquivModuleCocycle M N g)) = f
  rw [AddEquiv.symm_apply_apply]
  exact hg

/-- H⁰ of the genuine A-linear Hom complex is Hom in K(A). -/
def moduleZeroCohomologyEquivHomotopy : ModuleHomCohomology M N 0 ≃+
    ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj N) :=
  (QuotientAddGroup.quotientAddEquivOfEq (moduleCocycleToHomotopy_ker M N).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (moduleCocycleToHomotopy M N)
      (moduleCocycleToHomotopy_surjective M N))

/-- The same comparison starting with mathlib's actual R-module homology object. -/
def nativeModuleZeroCohomologyEquivHomotopy : (moduleHomComplex M N).homology 0 ≃+
    ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj N) :=
  (moduleHomCohomologyIso M N 0).toLinearEquiv.toAddEquiv.trans
    (moduleZeroCohomologyEquivHomotopy M N)

theorem moduleZeroCohomologyEquivHomotopy_mk (z : moduleCycles M N 0) :
    moduleZeroCohomologyEquivHomotopy M N (Submodule.Quotient.mk z) =
      (toModuleHomotopy A).map (moduleCocycleToStrictMap z) := rfl

end DGAlgebra
