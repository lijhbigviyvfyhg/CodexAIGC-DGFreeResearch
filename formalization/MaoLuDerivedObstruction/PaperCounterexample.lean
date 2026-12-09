import MaoLuDerivedObstruction.DerivedObstruction
import MaoLuDG.GradedPresentation

namespace MaoLuDerivedObstruction
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt
noncomputable section
variable (k : Type) [Field k] [IsAlgClosed k]

theorem original_graded_components_equal (q : ℤ) :
    (dgAlgebra (data1 k)).X.X q = (dgAlgebra (data2 k)).X.X q := rfl

theorem original_graded_multiplications_equal (i j q : ℤ) (h : i + j = q) :
    (algebraProduct (data1 k)).component i j q h =
      (algebraProduct (data2 k)).component i j q h := rfl

theorem original_graded_unit_components_equal :
    DGAlgebra.algebraUnitComponent (dgAlgebra (data1 k)) =
      DGAlgebra.algebraUnitComponent (dgAlgebra (data2 k)) := by
  rw [MaoLuExt.dg_algebraUnitComponent, MaoLuExt.dg_algebraUnitComponent]

/-- The paper's concrete pair has the same actual graded components, product
and unit, graded-isomorphic cohomology rings, and no derived triangle equivalence. -/
theorem paper_counterexample [CharZero k] :
    (∀ q : ℤ, (dgAlgebra (data1 k)).X.X q = (dgAlgebra (data2 k)).X.X q) ∧
    (∀ (i j q : ℤ) (h : i + j = q),
      (algebraProduct (data1 k)).component i j q h = (algebraProduct (data2 k)).component i j q h) ∧
    (DGAlgebra.algebraUnitComponent (dgAlgebra (data1 k)) =
      DGAlgebra.algebraUnitComponent (dgAlgebra (data2 k))) ∧
    (∃ e : CohomologyRing (data1 k) ≃ₐ[k] CohomologyRing (data2 k),
      ∀ (n : ℕ) (x : CohomologyRing (data1 k)),
        x ∈ cohomologyDegree (data1 k) n ↔ e x ∈ cohomologyDegree (data2 k) n) ∧
    ¬ AdditiveShiftDerivedEquivalent k :=
  ⟨original_graded_components_equal k, original_graded_multiplications_equal k,
    original_graded_unit_components_equal k,
    ⟨cohomologyRingsEquiv k, cohomologyRingsEquiv_graded k⟩,
    paper_derived_nonequivalence k⟩

end
end MaoLuDerivedObstruction
