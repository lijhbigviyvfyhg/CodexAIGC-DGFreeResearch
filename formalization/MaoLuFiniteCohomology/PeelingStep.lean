import MaoLuFiniteCohomology.StalkCells
import MaoLuFiniteCohomology.PeelingCohomology
import MaoLuFiniteCohomology.ShortExactThird
import MaoLuFiniteCohomology.StrictShiftCohomology

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
open MaoLuDG MaoLuExt MaoLuFiniteCells
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

theorem topCohomologySubmodule_finiteCell (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q))
    (hfin : Module.Finite k (M.X.homology 0)) :
    FiniteCell ((toDerived (dgAlgebra D)).obj (trivialModule D))
      ((toDerived (dgAlgebra D)).obj (topCohomologySubmodule M).toModule) :=
  original_stalkZero_finiteCell _ (topCohomologySubmodule_supported M hM)
    (topCohomologySubmodule_zero_finite M hfin)

theorem topCohomologyQuotient_finiteCohomology (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q))
    (hfd : finiteCohomology (dgAlgebra D) ((toDerived (dgAlgebra D)).obj M)) :
    finiteCohomology (dgAlgebra D)
      ((toDerived (dgAlgebra D)).obj (submoduleQuotient (topCohomologySubmodule M))) := by
  have hc := topCohomologySubmodule_finiteCell M hM (finiteCohomology_strict_finite _ M hfd 0)
  have ht := hc (finiteCohomology (dgAlgebra D)) inferInstance inferInstance (originalResidue_finiteCohomology D)
  exact strictShortExact_property_third _ _ (submoduleQuotientSequence (topCohomologySubmodule M))
    (submoduleQuotientSequence_shortExact _) ht hfd

theorem topCohomologyQuotient_bounded_model (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q)) :
    ∃ Q' : LeftModule (dgAlgebra D),
      ∃ π : submoduleQuotient (topCohomologySubmodule M) ⟶ Q',
        IsQuasiIso π ∧ ∀ q : ℤ, -1 < q → IsZero (Q'.X.X q) := by
  apply original_boundedAbove_model _ (-1)
  intro q hq
  by_cases hz : q = 0
  · subst q
    exact topCohomologyQuotient_zero M hM
  · exact component_zero_cohomology_zero _ _ q (topCohomologyQuotient_above M hM q (by omega))

theorem original_upperZero_base_cells (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q))
    (hfin : Module.Finite k (M.X.homology 0))
    (hbelow : ∀ q : ℤ, q < 0 → IsZero (M.X.homology q)) :
    FiniteCell ((toDerived (dgAlgebra D)).obj (trivialModule D)) ((toDerived (dgAlgebra D)).obj M) := by
  let T := topCohomologySubmodule M
  have hq : IsQuasiIso T.inclusion := by
    apply (quasiIso_iff _).2
    intro q
    rw [quasiIsoAt_iff_isIso_homologyMap]
    by_cases hz : q = 0
    · subst q
      exact topCohomologySubmodule_homology_isIso M hM
    · have hzT := topCohomologySubmodule_exact_ne M hM q hz
      have hzM : IsZero (M.X.homology q) := by
        by_cases hp : 0 < q
        · exact component_zero_cohomology_zero _ _ q (hM q hp)
        · exact hbelow q (by omega)
      exact ⟨⟨0, hzT.eq_of_src _ _, hzM.eq_of_src _ _⟩⟩
  letI : IsIso ((toDerived (dgAlgebra D)).map T.inclusion) := (toDerived_map_isIso_iff _ _).2 hq
  exact (FiniteCell _).prop_of_iso (asIso ((toDerived (dgAlgebra D)).map T.inclusion))
    (topCohomologySubmodule_finiteCell M hM hfin)

end
end MaoLuFiniteCohomology

