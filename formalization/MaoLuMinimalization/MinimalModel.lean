import MaoLuMinimalization.RemainderBasis
import MaoLuMinimalization.MinimalEntry

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]

/-- Actual repeated elementary cancellations give a minimal finite free model.
The termination measure is the sum of the component ranks on the fixed support. -/
theorem bounded_minimal_model (I : Ideal S) (hunit : ∀ a : S, a∉I → IsUnit a)
    (F : Finset ℤ) (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
    (hF : ∀ i : ℤ, i∉F → rank i=0) :
    ∃ (L : CochainComplex (ModuleCat.{0} S) ℤ) (r : ℤ→ℕ) (a : ∀ i : ℤ, Basis (Fin (r i)) S (L.X i)),
      (∀ i : ℤ, i∉F → r i=0) ∧ IsMinimalOverIdeal L r a I ∧ Nonempty (HomotopyEquiv K L) := by
  classical
  have h : ∀ (m : ℕ) (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
      (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i)),
      (∀ i : ℤ, i∉F → rank i=0) → (∑ i ∈ F, rank i)=m →
      ∃ (L : CochainComplex (ModuleCat.{0} S) ℤ) (r : ℤ→ℕ) (a : ∀ i : ℤ, Basis (Fin (r i)) S (L.X i)),
        (∀ i : ℤ, i∉F → r i=0) ∧ IsMinimalOverIdeal L r a I ∧ Nonempty (HomotopyEquiv K L) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro K rank b hF hsum
      by_cases hmin : IsMinimalOverIdeal K rank b I
      · exact ⟨K,rank,b,hF,hmin,⟨HomotopyEquiv.refl K⟩⟩
      · obtain ⟨p,ip,iq,u,hu⟩ := exists_unit_pivot K rank b I hunit hmin
        let L := pivotRemainder K rank b p ip iq u
        let r := reducedRank rank p
        let a := pivotRemainderBasis K rank b p ip iq u hu
        have hF' : ∀ i : ℤ, i∉F → r i=0 := reducedRank_vanishes rank p F hF
        have hlt : (∑ i ∈ F, r i)<m := (reducedRank_sum_lt rank p ip F hF).trans_eq hsum
        obtain ⟨N,s,c,hN,hc,⟨e⟩⟩ := ih _ hlt L r a hF' rfl
        exact ⟨N,s,c,hN,hc,⟨(pivotCancellation K rank b p ip iq u hu).trans e⟩⟩
  exact h _ K rank b hF rfl

theorem finite_minimal_model (I : Ideal S) (hunit : ∀ a : S, a∉I → IsUnit a)
    (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
    (hfinite : Set.Finite (Function.support rank)) :
    ∃ (L : CochainComplex (ModuleCat.{0} S) ℤ) (r : ℤ→ℕ) (a : ∀ i : ℤ, Basis (Fin (r i)) S (L.X i)),
      Set.Finite (Function.support r) ∧ IsMinimalOverIdeal L r a I ∧ Nonempty (HomotopyEquiv K L) := by
  classical
  let F := hfinite.toFinset
  have hF : ∀ i : ℤ, i∉F → rank i=0 := by
    intro i hi
    by_contra he
    exact hi (by simpa only [F,Set.Finite.mem_toFinset,Function.mem_support] using he)
  obtain ⟨L,r,a,hF',hmin,e⟩ := bounded_minimal_model I hunit F K rank b hF
  refine ⟨L,r,a,?_,hmin,e⟩
  apply F.finite_toSet.subset
  intro i hi
  by_contra he
  exact hi (hF' i he)

variable (k : Type) [Field k]

theorem truncated3_finite_minimal_model
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 3)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 3) (K.X i))
    (hfinite : Set.Finite (Function.support rank)) :
    ∃ (L : CochainComplex (ModuleCat (MaoLuExt.Truncated k 3)) ℤ) (r : ℤ→ℕ)
      (a : ∀ i : ℤ, Basis (Fin (r i)) (MaoLuExt.Truncated k 3) (L.X i)),
      Set.Finite (Function.support r) ∧
        IsMinimalOverIdeal L r a (RingHom.ker (MaoLuInvariants.constant3 (k := k)).toRingHom) ∧
          Nonempty (HomotopyEquiv K L) :=
  finite_minimal_model _ (fun x hx => (MaoLuInvariants.isUnit_iff_constant3 x).mpr hx) K rank b hfinite

theorem truncated4_finite_minimal_model
    (K : CochainComplex (ModuleCat (MaoLuExt.Truncated k 4)) ℤ) (rank : ℤ→ℕ)
    (b : ∀ i : ℤ, Basis (Fin (rank i)) (MaoLuExt.Truncated k 4) (K.X i))
    (hfinite : Set.Finite (Function.support rank)) :
    ∃ (L : CochainComplex (ModuleCat (MaoLuExt.Truncated k 4)) ℤ) (r : ℤ→ℕ)
      (a : ∀ i : ℤ, Basis (Fin (r i)) (MaoLuExt.Truncated k 4) (L.X i)),
      Set.Finite (Function.support r) ∧
        IsMinimalOverIdeal L r a (RingHom.ker (MaoLuInvariants.constant4 (k := k)).toRingHom) ∧
          Nonempty (HomotopyEquiv K L) :=
  finite_minimal_model _ (fun x hx => (MaoLuInvariants.isUnit_iff_constant4 x).mpr hx) K rank b hfinite

end
end MaoLuMinimalization
