import MaoLuFiniteCohomology.TopCohomologySubmodule

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
open MaoLuDG MaoLuExt
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

def stalkHomologyZeroIso (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, q ≠ 0 → IsZero (M.X.X q)) : M.X.homology 0 ≅ M.X.X 0 :=
  (M.X.isoHomologyπ (-1) 0 (by simp) ((hM (-1) (by decide)).eq_of_src _ _)).symm ≪≫
    M.X.iCyclesIso 0 1 (by simp) ((hM 1 (by decide)).eq_of_tgt _ _)

theorem stalkHomologyZeroIso_projection (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, q ≠ 0 → IsZero (M.X.X q)) :
    M.X.homologyπ 0 ≫ (stalkHomologyZeroIso M hM).hom = M.X.iCycles 0 := by
  simp only [stalkHomologyZeroIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    HomologicalComplex.isoHomologyπ_hom_inv_id_assoc, HomologicalComplex.iCyclesIso_hom]

theorem homologyMap_topProjection {K M : LeftModule (dgAlgebra D)}
    (hK : ∀ q : ℤ, q ≠ 0 → IsZero (K.X.X q))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) (f : K ⟶ M) :
    homologyMap f.hom 0 = (stalkHomologyZeroIso K hK).hom ≫ f.hom.f 0 ≫ topHomologyProjection M hM := by
  apply (cancel_epi (K.X.homologyπ 0)).1
  rw [homologyπ_naturality]
  rw [← Category.assoc (K.X.homologyπ 0) (stalkHomologyZeroIso K hK).hom,
    stalkHomologyZeroIso_projection]
  simp only [topHomologyProjection, Category.assoc]
  rw [← cyclesMap_i_assoc]
  simp only [HomologicalComplex.iCyclesIso_hom_inv_id_assoc]

theorem topCohomologySubmodule_projection_isIso (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) :
    IsIso ((topCohomologySubmodule M).inclusion.hom.f 0 ≫ topHomologyProjection M hM) := by
  let e := topCohomologyRangeEquiv M hM
  have he : (topCohomologySubmodule M).inclusion.hom.f 0 ≫ topHomologyProjection M hM =
      e.symm.toModuleIso.hom := by
    apply (cancel_epi e.toModuleIso.hom).1
    rw [show e.toModuleIso.hom ≫ e.symm.toModuleIso.hom = 𝟙 _ from by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact e.symm_apply_apply x]
    change topHomologySection M ≫ topHomologyProjection M hM = 𝟙 _
    exact topHomologySection_projection M hM
  rw [he]
  infer_instance

theorem topCohomologySubmodule_homology_isIso (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) :
    IsIso (homologyMap (topCohomologySubmodule M).inclusion.hom 0) := by
  rw [homologyMap_topProjection (topCohomologySubmodule_supported M hM) hM]
  letI := topCohomologySubmodule_projection_isIso M hM
  infer_instance

end
end MaoLuFiniteCohomology

