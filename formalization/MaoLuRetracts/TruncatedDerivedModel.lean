import MaoLuRetracts.DerivedFiniteModel

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
local instance truncatedDerivedModelDerivedCategory (T : Type) [CommRing T] : HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

theorem truncated3_derived_retract_model (k : Type) [Field k]
    (K : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated k 3)))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 3))).obj K)
    (r : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 3))).obj K⟶X)
    (hjr : j≫r=𝟙 X) :
    ∃ (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 3)) ℤ) (s : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (s i)) (MaoLuExt.Truncated k 3) (L.X i)), Set.Finite (Function.support s) ∧
        Nonempty ((DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 3))).obj L≅X) := by
  letI := MaoLuInvariants.truncated3_local (k := k)
  exact finite_free_derived_retract_model _
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant3 x).mpr hx)
    3 (constant3_kernel_cube k) K rank b hfinite X j r hjr

theorem truncated4_derived_retract_model (k : Type) [Field k]
    (K : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (X : DerivedCategory (ModuleCat.{0} (MaoLuExt.Truncated k 4)))
    (j : X⟶(DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 4))).obj K)
    (r : (DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 4))).obj K⟶X)
    (hjr : j≫r=𝟙 X) :
    ∃ (L : CochainComplex (ModuleCat.{0} (MaoLuExt.Truncated k 4)) ℤ) (s : ℤ→ℕ)
      (_ : ∀ i : ℤ, Basis (Fin (s i)) (MaoLuExt.Truncated k 4) (L.X i)), Set.Finite (Function.support s) ∧
        Nonempty ((DerivedCategory.Q (C := ModuleCat.{0} (MaoLuExt.Truncated k 4))).obj L≅X) := by
  letI := MaoLuInvariants.truncated4_local (k := k)
  exact finite_free_derived_retract_model _
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant4 x).mpr hx)
    4 (constant4_kernel_fourth k) K rank b hfinite X j r hjr


end
end MaoLuRetracts
