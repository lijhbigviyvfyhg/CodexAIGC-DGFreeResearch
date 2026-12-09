import MaoLuFiniteHom.RegularHom

namespace MaoLuFiniteHom
open CategoryTheory DGAlgebra MaoLuFiniteCells MaoLuFiniteCohomology
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

theorem finiteCohomology_compactTotalHom (Y : Derived A)
    (hY : finiteCohomology A Y) (X : Derived A)
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) : finiteTotalHom (k := k) X Y := by
  obtain ⟨Z, hZ, j, r, hjr⟩ := every_compact_DG_finiteCell_retract A X hX
  exact finiteTotalHom_retract Y j r hjr
    (hZ (finiteHomSource (k := k) Y) inferInstance inferInstance
      ((finiteCohomology_iff_regularTotalHom A Y).1 hY))

/-- Finite total cohomology is characterized by all compact probes. -/
theorem finiteCohomology_iff_compactTotalHom (Y : Derived A) :
    finiteCohomology A Y ↔
      ∀ X : Derived A, MaoLuCompact.IsCompact.{1,1,0} X → finiteTotalHom (k := k) X Y := by
  refine ⟨finiteCohomology_compactTotalHom A Y, fun hY => ?_⟩
  exact (finiteCohomology_iff_regularTotalHom A Y).2
    (hY _ (MaoLuTiltingAction.regularDerived_compact A))

end
end MaoLuFiniteHom
