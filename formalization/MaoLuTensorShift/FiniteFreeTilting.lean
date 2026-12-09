import MaoLuTensorShift.OrdinaryNegative

namespace MaoLuTensorShift
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module DGAlgebra
open MaoLuKoszulDual MaoLuBimod MaoLuExactModels MaoLuConstantModules MaoLuLocalTilting
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] [Nontrivial S]
local instance finiteFreeTiltingDerivedCategory (T : Type) [CommRing T] :
    HasDerivedCategory.{1} (ModuleCat.{0} T) := HasDerivedCategory.standard _

theorem finite_free_tilting_ordinary_normal_form (I : Ideal S) (hunit : ∀ a : S, a∉I→IsUnit a)
    (c : S) (hc : c≠0) (hann : ∀ a∈I, c*a=0)
    (P : DerivedBimodule (constantAlgebra (R := k) S) (constantAlgebra S))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra S) P)
    (K : CochainComplex (ModuleCat S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)) (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat S)).obj K≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat S)).obj
      ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S))) := by
  have hne : ¬IsZero ((DerivedCategory.Q (C := ModuleCat S)).obj K) :=
    fun hz => twoSidedTilting_ordinary_not_isZero P hP (e.isZero_iff.mp hz)
  have hneg : MaoLuMinimalization.HasNoNegativeDerivedSelfHom K :=
    (cochain_noNegative_iff K).mp (noNegativeSelfHom_of_iso e.symm (twoSidedTilting_ordinary_noNegative P hP))
  have hcomm : MaoLuMinimalization.HasCommutativeDerivedEnd K :=
    commutativeEnd_of_iso e.symm (twoSidedTilting_ordinary_commutativeEnd P hP)
  obtain ⟨p,⟨v⟩⟩ := MaoLuMinimalization.finite_free_derived_stalk_normal_form I hunit c hc hann K rank b hfinite hne hneg hcomm
  exact ⟨p,⟨e.symm≪≫v⟩⟩

theorem truncated3_finite_free_tilting_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 3)) (constantAlgebra (MaoLuExt.Truncated k 3)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 3)) P)
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 3))).obj K≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 3))).obj
      ((single (ModuleCat (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ) p).obj
        (ModuleCat.of (MaoLuExt.Truncated k 3) (MaoLuExt.Truncated k 3)))) :=
  finite_free_tilting_ordinary_normal_form (RingHom.ker (MaoLuInvariants.constant3 (k := k)).toRingHom)
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant3 x).mpr hx)
    (truncatedSocle k 3) (truncatedSocle_ne_zero k 3 (by decide)) (truncatedSocle3_ann k)
    P hP K rank b hfinite e

theorem truncated4_finite_free_tilting_normal_form
    (P : DerivedBimodule (constantAlgebra (R := k) (MaoLuExt.Truncated k 4)) (constantAlgebra (MaoLuExt.Truncated k 4)))
    (hP : MaoLuDerivedTensor.IsTwoSidedTilting (constantAlgebra (MaoLuExt.Truncated k 4)) P)
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (e : (DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj K≅ordinaryUnderlying P) :
    ∃ p : ℤ, Nonempty (ordinaryUnderlying P≅(DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj
      ((single (ModuleCat (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ) p).obj
        (ModuleCat.of (MaoLuExt.Truncated k 4) (MaoLuExt.Truncated k 4)))) :=
  finite_free_tilting_ordinary_normal_form (RingHom.ker (MaoLuInvariants.constant4 (k := k)).toRingHom)
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant4 x).mpr hx)
    (truncatedSocle k 4) (truncatedSocle_ne_zero k 4 (by decide)) (truncatedSocle4_ann k)
    P hP K rank b hfinite e

end
end MaoLuTensorShift
