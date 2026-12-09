import MaoLuFiniteCohomology.PeelingStep

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
open MaoLuDG MaoLuExt MaoLuFiniteCells
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

theorem original_upperZero_cells (n : ℕ) (M : LeftModule (dgAlgebra D))
    (hM : ∀ q : ℤ, 0 < q → IsZero (M.X.X q))
    (hfd : finiteCohomology (dgAlgebra D) ((toDerived (dgAlgebra D)).obj M))
    (hbelow : ∀ q : ℤ, q < -(n : ℤ) → IsZero (M.X.homology q)) :
    FiniteCell ((toDerived (dgAlgebra D)).obj (trivialModule D)) ((toDerived (dgAlgebra D)).obj M) := by
  induction n generalizing M with
  | zero =>
    exact original_upperZero_base_cells M hM (finiteCohomology_strict_finite _ M hfd 0)
      (fun q hq => hbelow q (by simpa using hq))
  | succ n ih =>
    let A := dgAlgebra D
    let L := toDerived A
    let P := FiniteCell (L.obj (trivialModule D))
    let T := topCohomologySubmodule M
    let Q := submoduleQuotient T
    have hTcell : P (L.obj T.toModule) :=
      topCohomologySubmodule_finiteCell M hM (finiteCohomology_strict_finite _ M hfd 0)
    have hQfd : finiteCohomology A (L.obj Q) := topCohomologyQuotient_finiteCohomology M hM hfd
    obtain ⟨Q', π, hπ, habove⟩ := topCohomologyQuotient_bounded_model M hM
    letI : IsIso (L.map π) := (toDerived_map_isIso_iff _ _).2 hπ
    have hQ'fd : finiteCohomology A (L.obj Q') := (finiteCohomology A).prop_of_iso (asIso (L.map π)) hQfd
    let N := (shiftFunctor (LeftModule A) (-1 : ℤ)).obj Q'
    have hNabove (q : ℤ) (hq : 0 < q) : IsZero (N.X.X q) :=
      (habove (q + -1) (by omega)).of_iso (strictShiftComponentIso A Q' (-1) q)
    have hNfd : finiteCohomology A (L.obj N) :=
      (strictProperty_shift_iff A (finiteCohomology A) Q' (-1)).2 hQ'fd
    have hNbelow (q : ℤ) (hq : q < -(n : ℤ)) : IsZero (N.X.homology q) := by
      have hzQ : IsZero (Q.X.homology (q + -1)) :=
        topCohomologyQuotient_below M hM (q + -1) (by omega)
          (hbelow (q + -1) (by omega))
      have hzQ' := (quasiIso_homology_zero_iff A π hπ (q + -1)).1 hzQ
      exact hzQ'.of_iso (strictShiftCohomologyIso A Q' (-1) q)
    have hNcell : P (L.obj N) := ih N hNabove hNfd hNbelow
    have hQ'cell : P (L.obj Q') := (strictProperty_shift_iff A P Q' (-1)).1 hNcell
    have hQcell : P (L.obj Q) := P.prop_of_iso (asIso (L.map π)).symm hQ'cell
    exact strictShortExact_property_middle A P (submoduleQuotientSequence T)
      (submoduleQuotientSequence_shortExact T) hTcell hQcell

end
end MaoLuFiniteCohomology

