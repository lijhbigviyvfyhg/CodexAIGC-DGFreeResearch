import DGAlgebra.ModuleHomFunctor

/-! Representatives for the actual cohomology of A-linear Hom complexes. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

def moduleCyclesIso (M N : LeftModule A) (n : ℤ) :
    (moduleHomComplex M N).cycles n ≅ ModuleCat.of R (moduleCycles M N n) :=
  (moduleHomComplex M N).cyclesIsoSc' (n - 1) n (n + 1) (by simp) (by simp) ≪≫
    ((moduleHomComplex M N).sc' (n - 1) n (n + 1)).moduleCatCyclesIso

@[reassoc]
theorem moduleCyclesIso_inv_iCycles (M N : LeftModule A) (n : ℤ) :
    (moduleCyclesIso M N n).inv ≫ (moduleHomComplex M N).iCycles n =
      ModuleCat.ofHom (moduleCycles M N n).subtype := by
  simp only [moduleCyclesIso, Iso.trans_inv, Category.assoc,
    cyclesIsoSc'_inv_iCycles, ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

def moduleCycleClass (M N : LeftModule A) (n : ℤ) :
    ModuleCat.of R (moduleCycles M N n) ⟶ (moduleHomComplex M N).homology n :=
  (moduleCyclesIso M N n).inv ≫ (moduleHomComplex M N).homologyπ n

set_option maxHeartbeats 1000000 in
@[reassoc]
theorem moduleCycleClass_comp_iso (M N : LeftModule A) (n : ℤ) :
    moduleCycleClass M N n ≫ (moduleHomCohomologyIso M N n).hom =
      ModuleCat.ofHom (moduleBoundaries M N n).mkQ := by
  dsimp only [moduleCycleClass, moduleCyclesIso, moduleHomCohomologyIso,
    Iso.trans_inv, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc, ← Category.assoc
    ((moduleHomComplex M N).homologyπ n)]
  erw [π_homologyIsoSc'_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  conv_lhs =>
    arg 2
    rw [ShortComplex.π_moduleCatCyclesIso_hom]
  rw [Iso.inv_hom_id_assoc]
  rfl

theorem nativeModuleZeroCohomologyEquivHomotopy_cycleClass (M N : LeftModule A)
    (z : moduleCycles M N 0) :
    nativeModuleZeroCohomologyLinearEquivHomotopy M N (moduleCycleClass M N 0 z) =
      (toModuleHomotopy A).map (moduleCocycleToStrictMap z) := by
  change moduleZeroCohomologyLinearEquivHomotopy M N
    ((moduleHomCohomologyIso M N 0).hom (moduleCycleClass M N 0 z)) = _
  have h := congrArg (fun f => f z) (moduleCycleClass_comp_iso M N 0)
  change (moduleHomCohomologyIso M N 0).hom (moduleCycleClass M N 0 z) =
    Submodule.Quotient.mk z at h
  rw [h]
  rfl

instance moduleCycleClass_epi (M N : LeftModule A) (n : ℤ) : Epi (moduleCycleClass M N n) := by
  dsimp [moduleCycleClass]
  infer_instance

end DGAlgebra
