import MaoLuExt.EndDG
import MaoLuExt.DerivedRing
import DGAlgebra.ModuleHomClass

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory HomologicalComplex DGAlgebra Polynomial
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

theorem trivialHom_exact (S : FiniteSemiFree D n) (q : ℤ) (hq : q≠0) :
    (moduleHomComplex (vectorModule S) (trivialModule D)).ExactAt q := by
  rw [(moduleHomComplex _ _).exactAt_iff' (q-1) q (q+1) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro f _
  refine ⟨0,?_⟩
  rw [trivialHom_eq_zero S hq f,map_zero]

theorem end_cohomology_vanishes1 (R : Type) [CommRing R] (q : ℤ) (hq : q≠0) :
    CategoryTheory.Limits.IsZero ((endDG1 R).X.homology q) := by
  haveI := end_to_trivial_quasiIso1 R
  apply (exactAt_iff_isZero_homology _ q).mp
  exact (exactAt_iff_of_quasiIsoAt (moduleHomPostcomp (vectorModule (semiFree1 R)) (dgAugmentation1 R)) q).mpr
    (trivialHom_exact (semiFree1 R) q hq)

theorem end_cohomology_vanishes2 (R : Type) [CommRing R] (q : ℤ) (hq : q≠0) :
    CategoryTheory.Limits.IsZero ((endDG2 R).X.homology q) := by
  haveI := end_to_trivial_quasiIso2 R
  apply (exactAt_iff_isZero_homology _ q).mp
  exact (exactAt_iff_of_quasiIsoAt (moduleHomPostcomp (vectorModule (semiFree2 R)) (dgAugmentation2 R)) q).mpr
    (trivialHom_exact (semiFree2 R) q hq)

/-- Native mathlib cohomology is identified with the actual composition algebra.
Negative-degree endomorphisms vanish, so no degree-zero boundaries are lost. -/
def nativeEndZeroEquiv (S : FiniteSemiFree D n) :
    (moduleHomComplex (vectorModule S) (vectorModule S)).homology 0 ≃ₗ[R] zeroEnd S :=
  (nativeModuleZeroCohomologyLinearEquivHomotopy (vectorModule S) (vectorModule S)).trans
    ((LinearEquiv.ofBijective (strictHomotopyEndMap S).toLinearMap
      (strictHomotopyEndMap_bijective S)).symm.trans (zeroStrictEquiv S).symm.toLinearEquiv)

theorem nativeEndZeroEquiv_cycleClass (S : FiniteSemiFree D n) (f : zeroEnd S) :
    nativeEndZeroEquiv S
      (moduleCycleClass (vectorModule S) (vectorModule S) 0
        ⟨zeroEndCochain S f,zeroEndCochain_closed S f⟩)=f := by
  let e := LinearEquiv.ofBijective (strictHomotopyEndMap S).toLinearMap (strictHomotopyEndMap_bijective S)
  let c := moduleCycleClass (vectorModule S) (vectorModule S) 0
    ⟨zeroEndCochain S f,zeroEndCochain_closed S f⟩
  have hz : nativeModuleZeroCohomologyLinearEquivHomotopy (vectorModule S) (vectorModule S) c=
      e ((zeroStrictEquiv S) f) :=
    nativeModuleZeroCohomologyEquivHomotopy_cycleClass _ _ _
  have hk := congrArg (fun x => (zeroStrictEquiv S).symm (e.symm x)) hz
  change nativeEndZeroEquiv S c=(zeroStrictEquiv S).symm (e.symm (e ((zeroStrictEquiv S) f))) at hk
  simpa using hk

/-- Every native zero cohomology class is represented by the stated actual
chain map. Together with `zeroEndCochain_product`, this checks the entire
cohomology-ring multiplication, rather than merely its underlying module. -/
theorem nativeEndZeroEquiv_symm (S : FiniteSemiFree D n) (f : zeroEnd S) :
    (nativeEndZeroEquiv S).symm f=
      moduleCycleClass (vectorModule S) (vectorModule S) 0
        ⟨zeroEndCochain S f,zeroEndCochain_closed S f⟩ := by
  apply (nativeEndZeroEquiv S).injective
  rw [LinearEquiv.apply_symm_apply,nativeEndZeroEquiv_cycleClass]

def nativeExtZeroComparison1 (R : Type) [CommRing R] :
    (endDG1 R).X.homology 0 ≃ₗ[R] ExtZero (data1 R) :=
  (nativeEndZeroEquiv (semiFree1 R)).trans
    ((resolutionDerivedEndEquiv (semiFree1 R)).toLinearEquiv.trans
      (conjugateEnd (augmentationDerivedIso (semiFree1 R) 0 (augF_df1 0) (dgAugmentation1_quasiIso R))).toLinearEquiv)

def nativeExtZeroComparison2 (R : Type) [CommRing R] :
    (endDG2 R).X.homology 0 ≃ₗ[R] ExtZero (data2 R) :=
  (nativeEndZeroEquiv (semiFree2 R)).trans
    ((resolutionDerivedEndEquiv (semiFree2 R)).toLinearEquiv.trans
      (conjugateEnd (augmentationDerivedIso (semiFree2 R) 0 (augF_df2 0) (dgAugmentation2_quasiIso R))).toLinearEquiv)

def extGenerator1 (R : Type) [CommRing R] [Nontrivial R] : ExtZero (data1 R) :=
  extPresentation1 R (AdjoinRoot.root ((X : R[X])^3))
def extGenerator2 (R : Type) [CommRing R] [Nontrivial R] : ExtZero (data2 R) :=
  extPresentation2 R (AdjoinRoot.root ((X : R[X])^4))

theorem truncated_root_pow (n : ℕ) : (AdjoinRoot.root ((X : R[X])^n))^n=0 := by
  simpa using AdjoinRoot.eval₂_root ((X : R[X])^n)

theorem extGenerator1_cube (R : Type) [CommRing R] [Nontrivial R] : (extGenerator1 R)^3=0 := by
  rw [extGenerator1,← map_pow,truncated_root_pow,map_zero]
theorem extGenerator2_fourth (R : Type) [CommRing R] [Nontrivial R] : (extGenerator2 R)^4=0 := by
  rw [extGenerator2,← map_pow,truncated_root_pow,map_zero]

theorem extGenerator1_square_ne_zero (R : Type) [CommRing R] [Nontrivial R] : (extGenerator1 R)^2≠0 := by
  rw [extGenerator1,← map_pow,map_ne_zero_iff]
  exact (truncatedBasis_apply (R:=R) (n:=3) ⟨2,by decide⟩) ▸ (truncatedBasis R 3).ne_zero ⟨2,by decide⟩
  exact (extPresentation1 R).injective
theorem extGenerator2_cube_ne_zero (R : Type) [CommRing R] [Nontrivial R] : (extGenerator2 R)^3≠0 := by
  rw [extGenerator2,← map_pow,map_ne_zero_iff]
  exact (truncatedBasis_apply (R:=R) (n:=4) ⟨3,by decide⟩) ▸ (truncatedBasis R 4).ne_zero ⟨3,by decide⟩
  exact (extPresentation2 R).injective

end
end MaoLuExt
