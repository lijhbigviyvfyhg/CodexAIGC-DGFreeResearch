import DGAlgebra.ModuleCohomology
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.CategoryTheory.Quotient.Linear

/-! Base-ring linearity of strict DG modules, homotopy classes and Hom cohomology. -/

universe u

open CategoryTheory CochainComplex HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

instance leftModuleHomModule (M N : LeftModule A) : Module R (M ⟶ N) :=
  (strictMapEquivModuleCocycle M N).module R

@[simp] theorem leftModule_smul_hom {M N : LeftModule A} (r : R) (f : M ⟶ N) :
    (r • f).hom = r • f.hom := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

instance leftModuleLinear : Linear R (LeftModule A) where
  smul_comp := by
    intro M N P r f g
    apply Mod_.hom_ext
    simp only [Mod_.comp_hom', leftModule_smul_hom, Linear.smul_comp]
  comp_smul := by
    intro M N P f r g
    apply Mod_.hom_ext
    simp only [Mod_.comp_hom', leftModule_smul_hom, Linear.comp_smul]

instance forgetModule_linear : (forgetModule A).Linear R where
  map_smul f r := leftModule_smul_hom r f

theorem cochain_ofHom_smul {K L : Complex.{u, u} R} (r : R) (f : K ⟶ L) :
    Cochain.ofHom (r • f) = r • Cochain.ofHom f := by
  apply Cochain.ext₀
  intro p
  simp

theorem ModuleHomotopic.smul {M N : LeftModule A} {f g : M ⟶ N}
    (h : ModuleHomotopic f g) (r : R) : ModuleHomotopic (r • f) (r • g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨r • s, ?_⟩
  change δ (-1) 0 (r • s.val) = _
  rw [δ_smul, hs]
  simp only [leftModule_smul_hom, cochain_ofHom_smul, smul_sub]

instance moduleHomotopyLinear : Linear R (ModuleHomotopyCategory A) := by
  letI : Preadditive (CategoryTheory.Quotient (moduleHomotopyRelation A)) :=
    inferInstanceAs (Preadditive (ModuleHomotopyCategory A))
  letI : (CategoryTheory.Quotient.functor (moduleHomotopyRelation A)).Additive :=
    inferInstanceAs ((toModuleHomotopy A).Additive)
  exact CategoryTheory.Quotient.linear R (moduleHomotopyRelation A)
    (fun r {_ _} _ _ h => ModuleHomotopic.smul h r)

instance toModuleHomotopy_linear : (toModuleHomotopy A).Linear R := by
  letI : Preadditive (CategoryTheory.Quotient (moduleHomotopyRelation A)) :=
    inferInstanceAs (Preadditive (ModuleHomotopyCategory A))
  letI : (CategoryTheory.Quotient.functor (moduleHomotopyRelation A)).Additive :=
    inferInstanceAs ((toModuleHomotopy A).Additive)
  exact CategoryTheory.Quotient.linear_functor R (moduleHomotopyRelation A)
    (fun r {_ _} _ _ h => ModuleHomotopic.smul h r)

variable (M N : LeftModule A)

def strictMapLinearEquivModuleCocycle : (M ⟶ N) ≃ₗ[R] moduleCycles M N 0 :=
  { strictMapEquivModuleCocycle M N with
    map_smul' := by
      intro r f
      change (strictMapEquivModuleCocycle M N)
        ((strictMapEquivModuleCocycle M N).symm (r • strictMapEquivModuleCocycle M N f)) = _
      exact (strictMapEquivModuleCocycle M N).apply_symm_apply _ }

theorem moduleCocycleToStrictMap_smul (r : R) (z : moduleCycles M N 0) :
    moduleCocycleToStrictMap (r • z) = r • moduleCocycleToStrictMap z :=
  (strictMapLinearEquivModuleCocycle M N).symm.map_smul r z

/-- The H⁰ Hom comparison is base-ring linear, not merely additive. -/
def moduleZeroCohomologyLinearEquivHomotopy : ModuleHomCohomology M N 0 ≃ₗ[R]
    ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj N) :=
  { moduleZeroCohomologyEquivHomotopy M N with
    map_smul' := by
      intro r x
      refine Submodule.Quotient.induction_on (moduleBoundaries M N 0) x ?_
      intro z
      change moduleZeroCohomologyEquivHomotopy M N (Submodule.Quotient.mk (r • z)) =
        r • moduleZeroCohomologyEquivHomotopy M N (Submodule.Quotient.mk z)
      rw [moduleZeroCohomologyEquivHomotopy_mk, moduleZeroCohomologyEquivHomotopy_mk,
        moduleCocycleToStrictMap_smul, Functor.map_smul] }

def nativeModuleZeroCohomologyLinearEquivHomotopy :
    (moduleHomComplex M N).homology 0 ≃ₗ[R]
      ((toModuleHomotopy A).obj M ⟶ (toModuleHomotopy A).obj N) :=
  (moduleHomCohomologyIso M N 0).toLinearEquiv.trans
    (moduleZeroCohomologyLinearEquivHomotopy M N)

end DGAlgebra
