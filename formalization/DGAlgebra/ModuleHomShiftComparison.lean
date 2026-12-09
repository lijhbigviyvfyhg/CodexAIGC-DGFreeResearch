import DGAlgebra.ModuleHomShiftNaturality

/-! Elementwise naturality of H^n Hom as shifted homotopy morphisms. -/

universe u

open CategoryTheory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleHomCohomologyEquivShiftedHom_precomp {M M' : LeftModule A}
    (f : M' ⟶ M) (N : LeftModule A) (n : ℤ) (x : (moduleHomComplex M N).homology n) :
    moduleHomCohomologyEquivShiftedHom M' N n (homologyMap (moduleHomPrecomp f N) n x) =
      (toModuleHomotopy A).map f ≫ moduleHomCohomologyEquivShiftedHom M N n x := by
  have h := congrArg (fun k => k x) (moduleHomCohomologyShiftIso_precomp f N n)
  change (moduleHomCohomologyShiftIso M' N n).hom (homologyMap (moduleHomPrecomp f N) n x) =
    homologyMap (moduleHomPrecomp f (shiftModule N n)) 0
      ((moduleHomCohomologyShiftIso M N n).hom x) at h
  change nativeModuleZeroCohomologyLinearEquivHomotopy M' (shiftModule N n)
    ((moduleHomCohomologyShiftIso M' N n).hom (homologyMap (moduleHomPrecomp f N) n x)) = _
  rw [h, nativeModuleZeroCohomologyEquivHomotopy_precomp]
  rfl

theorem moduleHomCohomologyEquivShiftedHom_postcomp (M : LeftModule A)
    {N N' : LeftModule A} (f : N ⟶ N') (n : ℤ) (x : (moduleHomComplex M N).homology n) :
    moduleHomCohomologyEquivShiftedHom M N' n (homologyMap (moduleHomPostcomp M f) n x) =
      moduleHomCohomologyEquivShiftedHom M N n x ≫
        (toModuleHomotopy A).map (moduleShiftStrictMap A f n) := by
  have h := congrArg (fun k => k x) (moduleHomCohomologyShiftIso_postcomp M f n)
  change (moduleHomCohomologyShiftIso M N' n).hom (homologyMap (moduleHomPostcomp M f) n x) =
    homologyMap (moduleHomPostcomp M (moduleShiftStrictMap A f n)) 0
      ((moduleHomCohomologyShiftIso M N n).hom x) at h
  change nativeModuleZeroCohomologyLinearEquivHomotopy M (shiftModule N' n)
    ((moduleHomCohomologyShiftIso M N' n).hom (homologyMap (moduleHomPostcomp M f) n x)) = _
  rw [h]
  exact nativeModuleZeroCohomologyEquivHomotopy_postcomp M (moduleShiftStrictMap A f n)
    ((moduleHomCohomologyShiftIso M N n).hom x)

end DGAlgebra
