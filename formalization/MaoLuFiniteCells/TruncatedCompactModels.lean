import MaoLuFiniteCells.OrdinaryFiniteRetract
import MaoLuRetracts.TruncatedDerivedModel

namespace MaoLuFiniteCells
open CategoryTheory HomologicalComplex Module
noncomputable section
variable (k : Type) [Field k]
local instance truncatedCompactModelsCategory (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

theorem truncated3_every_compact_finite_model (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated k 3)))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    ∃ (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 3)) ℤ) (r : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (r i)) (MaoLuExt.Truncated k 3) (L.X i)),
        Set.Finite (Function.support r) ∧ Nonempty ((DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 3))).obj L≅X) := by
  obtain ⟨K,r,b,hr,j,z,hjz⟩ := every_compact_ordinary_finiteFree_retract (R := k) X hX
  exact MaoLuRetracts.truncated3_derived_retract_model k K r b hr X j z hjz

theorem truncated4_every_compact_finite_model (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated k 4)))
    (hX : MaoLuCompact.IsCompact.{1,1,0} X) :
    ∃ (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 4)) ℤ) (r : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (r i)) (MaoLuExt.Truncated k 4) (L.X i)),
        Set.Finite (Function.support r) ∧ Nonempty ((DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj L≅X) := by
  obtain ⟨K,r,b,hr,j,z,hjz⟩ := every_compact_ordinary_finiteFree_retract (R := k) X hX
  exact MaoLuRetracts.truncated4_derived_retract_model k K r b hr X j z hjz

end
end MaoLuFiniteCells
