import MaoLuMinimalization.DerivedConditions

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]
local instance : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))

theorem socleExtremeMap_derivedClass_ne_zero (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (c : S) (hne : c≠0) (hc : ∀ a ∈ I, c*a=0) :
    (DerivedCategory.Q (C := ModuleCat S)).map (socleExtremeMap K rank b I hmin p q ip iq c hc)≠0 := by
  let f := socleExtremeMap K rank b I hmin p q ip iq c hc
  have hf : f.f q≠0 := by
    intro hz
    apply socleComponentMap_ne_zero K rank b p q ip iq c hne
    have he : f.f q ≫ (K.shiftFunctorObjXIso (p-q) q p (by omega)).hom=
        socleComponentMap K rank b p q ip iq c :=
      topToBottomMap_component K p q _
        (socleComponentMap_comp_d K rank b I hmin p q ip iq c hc)
        (socleComponentMap_d_comp K rank b I hmin p q ip iq c hc)
    exact he.symm.trans (by rw [hz,zero_comp])
  exact component_ne_zero_implies_derivedMap_ne_zero K (K⟦p-q⟧) q f
    (upper_bound_outgoing_zero K q hhi)
    (lower_bound_incoming_zero (K⟦p-q⟧) q
      (fun i hi => shift_lower_bound K p (p-q) hlo i (by omega))) hf

theorem minimal_derived_amplitude_zero (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (c : S) (hne : c≠0) (hc : ∀ a ∈ I, c*a=0) (hneg : HasNoNegativeDerivedSelfHom K) : p=q := by
  by_contra he
  have hn : p-q<0 := by omega
  exact socleExtremeMap_derivedClass_ne_zero K rank b I hmin p q ip iq hlo hhi c hne hc
    ((hneg (p-q) hn).elim _ _)

def minimalDerivedStalkIso [Nontrivial S] (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (p q : ℤ) (hpq : p≤q) (ip : Fin (rank p)) (iq : Fin (rank q))
    (hlo : ∀ i : ℤ, i < p → IsZero (K.X i)) (hhi : ∀ i : ℤ, q < i → IsZero (K.X i))
    (c : S) (hne : c≠0) (hc : ∀ a ∈ I, c*a=0)
    (hneg : HasNoNegativeDerivedSelfHom K) (hcomm : HasCommutativeDerivedEnd K) :
    K ≅ (single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S) := by
  have he := minimal_derived_amplitude_zero K rank b I hmin p q hpq ip iq hlo hhi c hne hc hneg
  have hs := supportedAt_of_bounds K p hlo (by simpa only [←he] using hhi)
  exact stalkRankOneIso K rank b p hs ip (supportedAt_derivedComm_implies_homotopyComm K p hs hcomm)

end
end MaoLuMinimalization
