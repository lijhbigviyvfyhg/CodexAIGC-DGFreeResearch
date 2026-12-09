import MaoLuLocalTilting.FiniteSupport

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuExt MaoLuInvariants
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]

theorem rank_support_nonempty_of_not_isZero (K : CochainComplex (ModuleCat.{0} S) ℤ)
    (rank : ℤ → ℕ) (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
    (hne : ¬IsZero K) : ∃ i : ℤ, rank i≠0 := by
  by_contra h
  apply hne
  apply (IsZero.iff_id_eq_zero K).mpr
  apply HomologicalComplex.hom_ext
  intro i
  have hall : ∀ j, rank j=0 := by simpa only [not_exists,not_not] using h
  have hi : rank i=0 := hall i
  exact (component_isZero_of_rank_zero K rank b i hi).eq_of_src _ _

variable (k : Type) [Field k]

theorem truncated3_finite_minimal_normal_form
    (K : CochainComplex (ModuleCat (Truncated k 3)) ℤ) (rank : ℤ → ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated k 3) (K.X i))
    (hfinite : Set.Finite (Function.support rank)) (hne : ¬IsZero K)
    (hmin : IsMinimalOverIdeal K rank b (RingHom.ker (constant3 (k := k)).toRingHom))
    (hneg : HasNoNegativeSelfHom K) (hcomm : HasCommutativeHomotopyEnd K) :
    ∃ p : ℤ, Nonempty (K ≅ (single (ModuleCat (Truncated k 3)) (ComplexShape.up ℤ) p).obj
      (ModuleCat.of (Truncated k 3) (Truncated k 3))) :=
  finite_minimal_stalk_normal_form K rank b hfinite
    (rank_support_nonempty_of_not_isZero K rank b hne) _ hmin (truncatedSocle k 3)
    (truncatedSocle_ne_zero k 3 (by decide)) (truncatedSocle3_ann k) hneg hcomm

theorem truncated4_finite_minimal_normal_form
    (K : CochainComplex (ModuleCat (Truncated k 4)) ℤ) (rank : ℤ → ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (Truncated k 4) (K.X i))
    (hfinite : Set.Finite (Function.support rank)) (hne : ¬IsZero K)
    (hmin : IsMinimalOverIdeal K rank b (RingHom.ker (constant4 (k := k)).toRingHom))
    (hneg : HasNoNegativeSelfHom K) (hcomm : HasCommutativeHomotopyEnd K) :
    ∃ p : ℤ, Nonempty (K ≅ (single (ModuleCat (Truncated k 4)) (ComplexShape.up ℤ) p).obj
      (ModuleCat.of (Truncated k 4) (Truncated k 4))) :=
  finite_minimal_stalk_normal_form K rank b hfinite
    (rank_support_nonempty_of_not_isZero K rank b hne) _ hmin (truncatedSocle k 4)
    (truncatedSocle_ne_zero k 4 (by decide)) (truncatedSocle4_ann k) hneg hcomm

end
end MaoLuLocalTilting
