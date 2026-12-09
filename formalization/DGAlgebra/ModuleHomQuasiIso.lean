import DGAlgebra.ModuleHomShiftComparison
import DGAlgebra.ModuleResolvingLocalization

/-! Quasi-isomorphism invariance of the actual Hom complexes with resolving arguments. -/

universe u

open CategoryTheory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleHomPostcomp_quasiIso (P : LeftModule A) (hP : IsKProjective P)
    {M N : LeftModule A} (f : M ⟶ N) (hf : IsQuasiIso f) :
    QuasiIso (moduleHomPostcomp P f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  let eM := moduleHomCohomologyEquivShiftedHom P M n
  let eN := moduleHomCohomologyEquivShiftedHom P N n
  apply (Function.Bijective.of_comp_iff' eN.bijective (homologyMap (moduleHomPostcomp P f) n)).1
  have hshift : IsQuasiIso (moduleShiftStrictMap A f n) := by
    change QuasiIso (f.hom⟦n⟧')
    exact (CochainComplex.quasiIso_shift_iff f.hom n).2 hf
  have hbij := homotopyKProjective_postcomp_bijective A ((isKProjective_iff P).1 hP)
    ((toModuleHomotopy A).map (moduleShiftStrictMap A f n))
    ((toModuleHomotopy_mem_quasiIso_iff A _).2 hshift)
  simpa only [Function.comp_def, eN, eM, moduleHomCohomologyEquivShiftedHom_postcomp] using
    hbij.comp eM.bijective

theorem moduleHomPrecomp_quasiIso {M N : LeftModule A} (f : M ⟶ N)
    (hf : IsQuasiIso f) (I : LeftModule A) (hI : IsKInjective I) :
    QuasiIso (moduleHomPrecomp f I) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  let eN := moduleHomCohomologyEquivShiftedHom N I n
  let eM := moduleHomCohomologyEquivShiftedHom M I n
  apply (Function.Bijective.of_comp_iff' eM.bijective (homologyMap (moduleHomPrecomp f I) n)).1
  have hbij := homotopyKInjective_precomp_bijective A
    ((isKInjective_iff (shiftModule I n)).1 (isKInjective_shift A I hI n))
    ((toModuleHomotopy A).map f) ((toModuleHomotopy_mem_quasiIso_iff A f).2 hf)
  simpa only [Function.comp_def, eM, eN, moduleHomCohomologyEquivShiftedHom_precomp] using
    hbij.comp eN.bijective

end DGAlgebra
