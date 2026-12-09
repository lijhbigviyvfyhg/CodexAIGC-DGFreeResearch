import MaoLuKoszulPerfect.UnitDerivedCompact
import MaoLuKoszulAdjunction.PaperGeneratorUnits

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulAdjunction
open MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section

variable {R : Type} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem existingDerivedUnit_isIso_of_hybrid (M : Bimod A B) (X : Derived A)
    (hX : IsIso ((derivedHomAdjunction M).unit.app X)) :
    IsIso ((existingDerivedHomAdjunction M).unit.app X) := by
  letI := hX
  rw [existingDerivedHomAdjunction,adjunction_ofNatIsoRight_unit_app]
  infer_instance

/-- The canonical derived adjunction unit is invertible on every compact
module over the original first Mao–Lu DG algebra. -/
theorem koszulDerivedUnitCompact1_isIso (k : Type) [Field k]
    (X : Derived (dgAlgebra (data1 k))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    IsIso ((koszulDerivedHomAdjunction1 k).unit.app X) := by
  letI : HasDerivedCategory.{1} (ModuleCat.{0} k) := HasDerivedCategory.standard _
  exact adjunction_comp_equivalence_unit_isIso (existingDerivedHomAdjunction (koszulBimodule1 k))
    (constantOppositeDerived (k := k) (E := Truncated k 3)).op X
    (existingDerivedUnit_isIso_of_hybrid (koszulBimodule1 k) X
      (derivedUnit_compact (koszulBimodule1 k) (koszulOppositeTarget1_isKInjective k)
        (canonicalBidualRegular1_quasiIso k) X hX))

/-- The same canonical unit theorem for every compact module over A₂. -/
theorem koszulDerivedUnitCompact2_isIso (k : Type) [Field k]
    (X : Derived (dgAlgebra (data2 k))) (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    IsIso ((koszulDerivedHomAdjunction2 k).unit.app X) := by
  letI : HasDerivedCategory.{1} (ModuleCat.{0} k) := HasDerivedCategory.standard _
  exact adjunction_comp_equivalence_unit_isIso (existingDerivedHomAdjunction (koszulBimodule2 k))
    (constantOppositeDerived (k := k) (E := Truncated k 4)).op X
    (existingDerivedUnit_isIso_of_hybrid (koszulBimodule2 k) X
      (derivedUnit_compact (koszulBimodule2 k) (koszulOppositeTarget2_isKInjective k)
        (canonicalBidualRegular2_quasiIso k) X hX))

end
end MaoLuKoszulPerfect
