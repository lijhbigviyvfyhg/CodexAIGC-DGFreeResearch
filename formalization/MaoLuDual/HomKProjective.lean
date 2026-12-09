import MaoLuDual.HomRightFunctor
import DGAlgebra.ModuleKResolutionComparison
import DGAlgebra.ModuleHomShiftComparison

namespace MaoLuDual
open CategoryTheory HomologicalComplex MaoLuBimod DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- Hom into any target respects quasi-isomorphisms between K-projective sources. -/
theorem moduleHomPrecomp_quasiIso_of_KProjective {P Q : LeftModule A}
    (f : P ⟶ Q) (hf : IsQuasiIso f) (hP : IsKProjective P) (hQ : IsKProjective Q)
    (N : LeftModule A) : QuasiIso (moduleHomPrecomp f N) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap,ConcreteCategory.isIso_iff_bijective]
  let eQ := moduleHomCohomologyEquivShiftedHom Q N n
  let eP := moduleHomCohomologyEquivShiftedHom P N n
  apply (Function.Bijective.of_comp_iff' eP.bijective (homologyMap (moduleHomPrecomp f N) n)).1
  let s := (toModuleHomotopy A).map f
  haveI : IsIso s := (homotopyKProjective_quasiIso_iff_isIso A
    ((isKProjective_iff P).1 hP) ((isKProjective_iff Q).1 hQ) s).1
      ((toModuleHomotopy_mem_quasiIso_iff A f).2 hf)
  have hbij : Function.Bijective (fun g : (toModuleHomotopy A).obj Q ⟶
      (toModuleHomotopy A).obj (shiftModule N n) => s ≫ g) := by
    convert (Linear.homCongr R (asIso s).symm
      (Iso.refl ((toModuleHomotopy A).obj (shiftModule N n)))).bijective using 1
    funext g
    simp only [Linear.homCongr_apply,Iso.symm_inv,asIso_hom,Iso.refl_hom,Category.comp_id]
  simpa only [Function.comp_def,eP,eQ,moduleHomCohomologyEquivShiftedHom_precomp,s] using
    hbij.comp eQ.bijective

theorem homRightPrecomp_quasiIso (M : Bimod A B) {P Q : LeftModule A}
    (f : P ⟶ Q) (hf : IsQuasiIso f) (hP : IsKProjective P) (hQ : IsKProjective Q) :
    bimoduleQuasiIsomorphisms (baseAlgebra R) B (homRightPrecomp M f) :=
  moduleHomPrecomp_quasiIso_of_KProjective f hf hP hQ (leftUnderlying M)

end
end MaoLuDual
