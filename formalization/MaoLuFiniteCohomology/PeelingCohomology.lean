import MaoLuFiniteCohomology.TopCohomologyComparison
import MaoLuFiniteCohomology.TailQuotient

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
open MaoLuDG MaoLuExt
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

theorem topCohomologySubmodule_exact_ne (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) (q : ℤ) (hq : q ≠ 0) :
    IsZero ((topCohomologySubmodule M).toModule.X.homology q) := by
  apply (exactAt_iff_isZero_homology (topCohomologySubmodule M).toModule.X q).1
  exact ShortComplex.exact_of_isZero_X₂ ((topCohomologySubmodule M).toModule.X.sc q)
    (topCohomologySubmodule_supported M hM q hq)

theorem topCohomologyQuotient_zero (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) :
    IsZero ((submoduleQuotient (topCohomologySubmodule M)).X.homology 0) := by
  let T := topCohomologySubmodule M
  let seq := (submoduleQuotientSequence T).map (forgetModule (dgAlgebra D))
  have hex : seq.ShortExact := (moduleShortExact_iff_underlying _ _).1 (submoduleQuotientSequence_shortExact T)
  letI : IsIso (homologyMap seq.f 0) := by
    change IsIso (homologyMap (topCohomologySubmodule M).inclusion.hom 0)
    exact topCohomologySubmodule_homology_isIso M hM
  have hg : homologyMap seq.g 0 = 0 := by
    apply (cancel_epi (homologyMap seq.f 0)).1
    rw [comp_zero, ← homologyMap_comp, seq.zero, homologyMap_zero]
  exact (hex.homology_exact₃ 0 1 (by decide)).isZero_X₂ hg
    ((topCohomologySubmodule_exact_ne M hM 1 (by decide)).eq_of_tgt _ _)

theorem topCohomologyQuotient_below (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) (q : ℤ) (hq : q < 0)
    (hz : IsZero (M.X.homology q)) :
    IsZero ((submoduleQuotient (topCohomologySubmodule M)).X.homology q) := by
  let T := topCohomologySubmodule M
  let seq := (submoduleQuotientSequence T).map (forgetModule (dgAlgebra D))
  have hex : seq.ShortExact := (moduleShortExact_iff_underlying _ _).1 (submoduleQuotientSequence_shortExact T)
  have hδ : hex.δ q (q + 1) (by rfl) = 0 := by
    by_cases hq1 : q + 1 = 0
    · haveI : IsIso (homologyMap seq.f (q + 1)) := by
        change IsIso (homologyMap (topCohomologySubmodule M).inclusion.hom (q + 1))
        rw [hq1]
        exact topCohomologySubmodule_homology_isIso M hM
      apply (cancel_mono (homologyMap seq.f (q + 1))).1
      rw [zero_comp, hex.δ_comp]
    · exact (topCohomologySubmodule_exact_ne M hM (q + 1) hq1).eq_of_tgt _ _
  exact (hex.homology_exact₃ q (q + 1) (by rfl)).isZero_X₂ (hz.eq_of_src _ _) hδ

theorem topCohomologyQuotient_above (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) (q : ℤ) (hq : 0 < q) :
    IsZero ((submoduleQuotient (topCohomologySubmodule M)).X.X q) :=
  originalTailQuotient_above _ _ _ q hq

end
end MaoLuFiniteCohomology

