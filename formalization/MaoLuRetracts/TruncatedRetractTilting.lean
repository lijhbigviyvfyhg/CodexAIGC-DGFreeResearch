import MaoLuRetracts.RetractTilting

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module DGAlgebra
open MaoLuKoszulDual MaoLuBimod MaoLuExactModels MaoLuConstantModules MaoLuLocalTilting
noncomputable section
variable {k : Type} [Field k]
local instance truncatedRetractTiltingDerivedCategory (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

theorem truncated3_finite_retract_tilting_DG_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P)
    (K : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (j : ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 3))).obj K)
    (r : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 3))).obj K⟶ordinaryUnderlying P)
    (hjr : j≫r=𝟙 (ordinaryUnderlying P)) :
    ∃ n : ℤ, Nonempty ((derivedForgetRightAction (constantAlgebra (R := k) (MaoLuExt.Truncated k 3))
      (constantAlgebra (MaoLuExt.Truncated k 3))).obj P ≅
      (((toDerived (constantAlgebra (MaoLuExt.Truncated k 3))).obj
        (regularModule (constantAlgebra (MaoLuExt.Truncated k 3))))⟦n⟧)) := by
  letI := MaoLuInvariants.truncated3_local (k := k)
  exact finite_retract_tilting_DG_normal_form (RingHom.ker (MaoLuInvariants.constant3 (k := k)).toRingHom)
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant3 x).mpr hx)
    3 (constant3_kernel_cube k)
    (truncatedSocle k 3) (truncatedSocle_ne_zero k 3 (by decide)) (truncatedSocle3_ann k)
    P hP K rank b hfinite j r hjr

theorem truncated4_finite_retract_tilting_DG_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P)
    (K : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (j : ordinaryUnderlying P⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 4))).obj K)
    (r : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 4))).obj K⟶ordinaryUnderlying P)
    (hjr : j≫r=𝟙 (ordinaryUnderlying P)) :
    ∃ n : ℤ, Nonempty ((derivedForgetRightAction (constantAlgebra (R := k) (MaoLuExt.Truncated k 4))
      (constantAlgebra (MaoLuExt.Truncated k 4))).obj P ≅
      (((toDerived (constantAlgebra (MaoLuExt.Truncated k 4))).obj
        (regularModule (constantAlgebra (MaoLuExt.Truncated k 4))))⟦n⟧)) := by
  letI := MaoLuInvariants.truncated4_local (k := k)
  exact finite_retract_tilting_DG_normal_form (RingHom.ker (MaoLuInvariants.constant4 (k := k)).toRingHom)
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant4 x).mpr hx)
    4 (constant4_kernel_fourth k)
    (truncatedSocle k 4) (truncatedSocle_ne_zero k 4 (by decide)) (truncatedSocle4_ann k)
    P hP K rank b hfinite j r hjr

end
end MaoLuRetracts
