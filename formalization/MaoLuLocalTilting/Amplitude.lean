import MaoLuLocalTilting.MinimalSocle
import MaoLuLocalTilting.TruncatedSocle

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable {S : Type} [CommRing S]

/-- Negative self-Homs in the actual homotopy category vanish. -/
def HasNoNegativeSelfHom (K : CochainComplex (ModuleCat S) ℤ) : Prop :=
  ∀ n : ℤ, n < 0 → Subsingleton
    ((HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).obj (K⟦n⟧))

variable (K : CochainComplex (ModuleCat S) ℤ) (rank : ℤ → ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))

def socleExtremeMap (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (ip : Fin (rank p)) (iq : Fin (rank q))
    (c : S) (hc : ∀ a ∈ I, c*a=0) : K ⟶ K⟦p-q⟧ :=
  topToBottomMap K p q (socleComponentMap K rank b p q ip iq c)
    (socleComponentMap_comp_d K rank b I hmin p q ip iq c hc)
    (socleComponentMap_d_comp K rank b I hmin p q ip iq c hc)

theorem socleExtremeMap_class_ne_zero (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (c : S) (hne : c ≠ 0) (hc : ∀ a ∈ I, c*a=0) :
    (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map
      (socleExtremeMap K rank b I hmin p q ip iq c hc) ≠ 0 :=
  topToBottomMap_homotopyClass_ne_zero K p q hlo hhi _ _ _
    (socleComponentMap_ne_zero K rank b p q ip iq c hne)

theorem minimal_amplitude_zero (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (hpq : p ≤ q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (c : S) (hne : c ≠ 0) (hc : ∀ a ∈ I, c*a=0)
    (hneg : HasNoNegativeSelfHom K) : p=q := by
  by_contra he
  have hn : p-q<0 := by omega
  have hz : (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map
      (socleExtremeMap K rank b I hmin p q ip iq c hc) = 0 := (hneg (p-q) hn).elim _ _
  exact socleExtremeMap_class_ne_zero K rank b I hmin p q ip iq hlo hhi c hne hc hz

variable (k : Type) [Field k]

theorem truncated3_minimal_amplitude_zero
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ → ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hmin : IsMinimalOverIdeal K rank b (RingHom.ker (MaoLuInvariants.constant3 (k := k)).toRingHom))
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (hneg : HasNoNegativeSelfHom K) : p=q :=
  minimal_amplitude_zero K rank b _ hmin p q hpq ip iq hlo hhi (truncatedSocle k 3)
    (truncatedSocle_ne_zero k 3 (by decide)) (truncatedSocle3_ann k) hneg

theorem truncated4_minimal_amplitude_zero
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ → ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hmin : IsMinimalOverIdeal K rank b (RingHom.ker (MaoLuInvariants.constant4 (k := k)).toRingHom))
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (hneg : HasNoNegativeSelfHom K) : p=q :=
  minimal_amplitude_zero K rank b _ hmin p q hpq ip iq hlo hhi (truncatedSocle k 4)
    (truncatedSocle_ne_zero k 4 (by decide)) (truncatedSocle4_ann k) hneg

end
end MaoLuLocalTilting
