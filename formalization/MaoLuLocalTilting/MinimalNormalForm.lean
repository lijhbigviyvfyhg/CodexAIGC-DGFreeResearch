import MaoLuLocalTilting.Amplitude
import MaoLuLocalTilting.StalkRank

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]

/-- A bounded minimal finite free complex with the indicated actual homotopy-category
self-Hom properties is a rank-one stalk. The existence of such a model for an
arbitrary derived-invertible bimodule is a separate assertion. -/
def minimalStalkIso (K : CochainComplex (ModuleCat S) ℤ) (rank : ℤ → ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
    (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (c : S) (hne : c≠0) (hc : ∀ a ∈ I, c*a=0)
    (hneg : HasNoNegativeSelfHom K) (hcomm : HasCommutativeHomotopyEnd K) :
    K ≅ (single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S) := by
  have he := minimal_amplitude_zero K rank b I hmin p q hpq ip iq hlo hhi c hne hc hneg
  have hs : SupportedAt K p := supportedAt_of_bounds K p hlo (by simpa only [←he] using hhi)
  exact stalkRankOneIso K rank b p hs ip hcomm

def minimalShiftedFreeIso (K : CochainComplex (ModuleCat S) ℤ) (rank : ℤ → ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
    (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (c : S) (hne : c≠0) (hc : ∀ a ∈ I, c*a=0)
    (hneg : HasNoNegativeSelfHom K) (hcomm : HasCommutativeHomotopyEnd K) :
    K ≅ ((CochainComplex.singleFunctor (ModuleCat S) 0).obj (ModuleCat.of S S))⟦-p⟧ :=
  minimalStalkIso K rank b I hmin p q hpq ip iq hlo hhi c hne hc hneg hcomm ≪≫
    ((CochainComplex.singleFunctors (ModuleCat S)).shiftIso (-p) p 0 (by omega)).symm.app _

variable (k : Type) [Field k]

def truncated3MinimalStalkIso
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ → ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hmin : IsMinimalOverIdeal K rank b (RingHom.ker (MaoLuInvariants.constant3 (k := k)).toRingHom))
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (hneg : HasNoNegativeSelfHom K) (hcomm : HasCommutativeHomotopyEnd K) :
    K ≅ (single (ModuleCat (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ) p).obj
      (ModuleCat.of (MaoLuExt.Truncated k 3) (MaoLuExt.Truncated k 3)) :=
  minimalStalkIso K rank b _ hmin p q hpq ip iq hlo hhi (truncatedSocle k 3)
    (truncatedSocle_ne_zero k 3 (by decide)) (truncatedSocle3_ann k) hneg hcomm

def truncated4MinimalStalkIso
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ → ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hmin : IsMinimalOverIdeal K rank b (RingHom.ker (MaoLuInvariants.constant4 (k := k)).toRingHom))
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (hneg : HasNoNegativeSelfHom K) (hcomm : HasCommutativeHomotopyEnd K) :
    K ≅ (single (ModuleCat (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ) p).obj
      (ModuleCat.of (MaoLuExt.Truncated k 4) (MaoLuExt.Truncated k 4)) :=
  minimalStalkIso K rank b _ hmin p q hpq ip iq hlo hhi (truncatedSocle k 4)
    (truncatedSocle_ne_zero k 4 (by decide)) (truncatedSocle4_ann k) hneg hcomm

end
end MaoLuLocalTilting
