import MaoLuMinimalization.DerivedAmplitude

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]
local instance : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

/-- A normal form from actual derived self-Hom hypotheses, with no minimal-model
or faithful-localization hypothesis supplied by the caller. Bounded finite
freeness is explicit and is not asserted here for every DPic object. -/
theorem finite_free_derived_stalk_normal_form (I : Ideal S) (hunit : ∀ a : S, a∉I → IsUnit a)
    (c : S) (hc : c≠0) (hann : ∀ a ∈ I, c*a=0)
    (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (hne : ¬IsZero ((DerivedCategory.Q (C := ModuleCat S)).obj K))
    (hneg : HasNoNegativeDerivedSelfHom K) (hcomm : HasCommutativeDerivedEnd K) :
    ∃ p : ℤ, Nonempty
      ((DerivedCategory.Q (C := ModuleCat S)).obj K ≅ (DerivedCategory.Q (C := ModuleCat S)).obj
        ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S))) := by
  obtain ⟨L,r,a,hL,hmin,⟨e⟩⟩ := finite_minimal_model I hunit K rank b hfinite
  let E := derivedIsoOfHomotopyEquiv e
  have hneL : ¬IsZero L := fun h => hne (E.isZero_iff.mpr (derived_isZero_of_isZero L h))
  obtain ⟨p,q,hpq,⟨ip⟩,⟨iq⟩,hlo,hhi⟩ := exists_extreme_degrees L r a hL
    (rank_support_nonempty_of_not_isZero L r a hneL)
  let f := minimalDerivedStalkIso L r a I hmin p q hpq ip iq hlo hhi c hc hann
    (noNegativeDerivedSelfHom_of_iso E hneg) (commutativeDerivedEnd_of_iso E hcomm)
  exact ⟨p,⟨E ≪≫ (DerivedCategory.Q (C := ModuleCat S)).mapIso f⟩⟩

variable (k : Type) [Field k]

theorem truncated3_finite_free_derived_normal_form
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (hne : ¬IsZero ((DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 3))).obj K))
    (hneg : HasNoNegativeDerivedSelfHom K) (hcomm : HasCommutativeDerivedEnd K) :
    ∃ p : ℤ, Nonempty
      ((DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 3))).obj K ≅
        (DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 3))).obj
          ((single (ModuleCat (MaoLuExt.Truncated k 3)) (ComplexShape.up ℤ) p).obj
            (ModuleCat.of (MaoLuExt.Truncated k 3) (MaoLuExt.Truncated k 3)))) :=
  finite_free_derived_stalk_normal_form
    (RingHom.ker (MaoLuInvariants.constant3 (k := k)).toRingHom)
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant3 x).mpr hx)
    (truncatedSocle k 3) (truncatedSocle_ne_zero k 3 (by decide)) (truncatedSocle3_ann k)
    K rank b hfinite hne hneg hcomm

theorem truncated4_finite_free_derived_normal_form
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hfinite : Set.Finite (Function.support rank))
    (hne : ¬IsZero ((DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj K))
    (hneg : HasNoNegativeDerivedSelfHom K) (hcomm : HasCommutativeDerivedEnd K) :
    ∃ p : ℤ, Nonempty
      ((DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj K ≅
        (DerivedCategory.Q (C := ModuleCat (MaoLuExt.Truncated k 4))).obj
          ((single (ModuleCat (MaoLuExt.Truncated k 4)) (ComplexShape.up ℤ) p).obj
            (ModuleCat.of (MaoLuExt.Truncated k 4) (MaoLuExt.Truncated k 4)))) :=
  finite_free_derived_stalk_normal_form
    (RingHom.ker (MaoLuInvariants.constant4 (k := k)).toRingHom)
    (fun x hx => (MaoLuInvariants.isUnit_iff_constant4 x).mpr hx)
    (truncatedSocle k 4) (truncatedSocle_ne_zero k 4 (by decide)) (truncatedSocle4_ann k)
    K rank b hfinite hne hneg hcomm

end
end MaoLuMinimalization
