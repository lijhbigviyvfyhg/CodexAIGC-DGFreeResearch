import MaoLuFiniteCohomology.FiniteGeneration

namespace MaoLuFiniteCohomology
open CategoryTheory CategoryTheory.Limits DGAlgebra HomologicalComplex
open MaoLuDG MaoLuExt MaoLuFiniteCells MaoLuKoszulRestricted
noncomputable section
variable {k : Type} [Field k] {D : DGData k}

/-- Every actual finite-total-cohomology derived module is built using
finitely many triangles and shifts of the original residue module. -/
theorem original_finiteCohomology_finiteCell (X : Derived (dgAlgebra D))
    (hX : finiteCohomology (dgAlgebra D) X) :
    FiniteCell ((toDerived (dgAlgebra D)).obj (trivialModule D)) X := by
  let A := dgAlgebra D
  let L := toDerived A
  let P := FiniteCell (L.obj (trivialModule D))
  obtain ⟨M, N, hM, ⟨e⟩⟩ := original_finiteCohomology_bounded_model X hX
  have hMfd : finiteCohomology A (L.obj M) := (finiteCohomology A).prop_of_iso e.symm hX
  obtain ⟨B, hB⟩ := finiteCohomology_boundedBelow A hX
  let d := (N - B).toNat
  have hd : N - B ≤ (d : ℤ) := by dsimp [d]; omega
  let M' := (shiftFunctor (LeftModule A) N).obj M
  have hM'above (q : ℤ) (hq : 0 < q) : IsZero (M'.X.X q) :=
    (hM (q + N) (by omega)).of_iso (strictShiftComponentIso A M N q)
  have hM'fd : finiteCohomology A (L.obj M') :=
    (strictProperty_shift_iff A (finiteCohomology A) M N).2 hMfd
  have hM'below (q : ℤ) (hq : q < -(d : ℤ)) : IsZero (M'.X.homology q) := by
    let h := strictShiftCohomologyIso A M N q ≪≫
      ((derivedCohomologyFactors A (q + N)).app M).symm ≪≫
        (derivedCohomology A (q + N)).mapIso e
    exact (hB (q + N) (by omega)).of_iso h
  have hc : P (L.obj M') := original_upperZero_cells d M' hM'above hM'fd hM'below
  exact P.prop_of_iso e ((strictProperty_shift_iff A P M N).1 hc)

theorem original_finiteCohomology_iff_retractCells (X : Derived (dgAlgebra D)) :
    finiteCohomology (dgAlgebra D) X ↔
      retractCells ((toDerived (dgAlgebra D)).obj (trivialModule D)) X := by
  constructor
  · intro hX
    exact finiteCell_retractCells (original_finiteCohomology_finiteCell X hX)
  · exact retractCells_minimal _ _ inferInstance inferInstance
      (fun _ _ j r h hY => finiteCohomology_retract _ j r h hY) (originalResidue_finiteCohomology D) X

end
end MaoLuFiniteCohomology

