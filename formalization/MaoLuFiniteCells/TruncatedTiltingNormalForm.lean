import MaoLuFiniteCells.TruncatedCompactModels
import MaoLuRetracts.TruncatedRetractTilting

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module DGAlgebra
open MaoLuKoszulDual MaoLuBimod MaoLuExactModels MaoLuConstantModules
noncomputable section
variable {k : Type} [Field k]
local instance truncatedFullTiltingCategory (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

/-- Every actual two-sided tilting bimodule over the cubic truncated algebra
has a regular-shift left module. No finite model or Hom hypothesis is supplied. -/
theorem truncated3_tilting_DG_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P) :
    ∃ n : ℤ, Nonempty ((derivedForgetRightAction (constantAlgebra (R := k) (MaoLuExt.Truncated k 3))
      (constantAlgebra (MaoLuExt.Truncated k 3))).obj P ≅
      (((toDerived (constantAlgebra (MaoLuExt.Truncated k 3))).obj
        (regularModule (constantAlgebra (MaoLuExt.Truncated k 3))))⟦n⟧)) := by
  obtain ⟨K,r,b,hr,j,z,hjz⟩ := every_compact_ordinary_finiteFree_retract (R := k)
    (ordinaryUnderlying P) (twoSidedTilting_ordinary_compact P hP)
  exact MaoLuRetracts.truncated3_finite_retract_tilting_DG_normal_form P hP K r b hr j z hjz

theorem truncated4_tilting_DG_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P) :
    ∃ n : ℤ, Nonempty ((derivedForgetRightAction (constantAlgebra (R := k) (MaoLuExt.Truncated k 4))
      (constantAlgebra (MaoLuExt.Truncated k 4))).obj P ≅
      (((toDerived (constantAlgebra (MaoLuExt.Truncated k 4))).obj
        (regularModule (constantAlgebra (MaoLuExt.Truncated k 4))))⟦n⟧)) := by
  obtain ⟨K,r,b,hr,j,z,hjz⟩ := every_compact_ordinary_finiteFree_retract (R := k)
    (ordinaryUnderlying P) (twoSidedTilting_ordinary_compact P hP)
  exact MaoLuRetracts.truncated4_finite_retract_tilting_DG_normal_form P hP K r b hr j z hjz

end
end MaoLuFiniteCells
