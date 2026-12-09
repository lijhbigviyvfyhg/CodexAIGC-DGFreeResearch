import MaoLuMinimalization.PivotImage
import MaoLuMinimalization.ImageComponent
import MaoLuMinimalization.DeletedBasis

namespace MaoLuMinimalization
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module MaoLuLocalTilting
noncomputable section
variable {S : Type} [CommRing S]

def reducedRank (rank : ℤ→ℕ) (p i : ℤ) : ℕ := if i=p ∨ i=p+1 then rank i-1 else rank i

theorem reducedRank_le (rank : ℤ→ℕ) (p i : ℤ) : reducedRank rank p i≤rank i := by
  unfold reducedRank
  split_ifs
  · exact Nat.sub_le _ _
  · rfl

theorem reducedRank_low_lt (rank : ℤ→ℕ) (p : ℤ) (ip : Fin (rank p)) : reducedRank rank p p<rank p := by
  simp only [reducedRank,or_true,true_or,ite_true]
  have hr := ip.isLt
  omega

variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ→ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
  (p : ℤ) (ip : Fin (rank p)) (iq : Fin (rank (p+1))) (u : Sˣ)

def pivotRemainderBasis
    (hu : basisCoordinate (b (p+1)) iq (K.d p (p+1) (b p ip))=(u:S)) (i : ℤ) :
    Basis (Fin (reducedRank rank p i)) S ((pivotRemainder K rank b p ip iq u).X i) := by
  classical
  by_cases hi : i=p
  · subst i
    simpa only [reducedRank,eq_self,true_or,ite_true] using
      (pivotLowBasis K rank b p ip iq u hu).reindex (deletedFinEquiv ip)
  · by_cases hi' : i=p+1
    · subst i
      simpa only [reducedRank,eq_self,or_true,ite_true] using
        (pivotHighBasis K rank b p ip iq u hu).reindex (deletedFinEquiv iq)
    · have e := imageComponentEquivOfId K (pivotProjection K rank b p ip iq u) i
        (pivotProjection_off K rank b p ip iq u i hi hi')
      simpa only [reducedRank,if_neg (not_or.mpr ⟨hi,hi'⟩)] using (b i).map e.symm

theorem reducedRank_vanishes (rank : ℤ→ℕ) (p : ℤ) (F : Finset ℤ)
    (hF : ∀ i : ℤ, i∉F → rank i=0) : ∀ i : ℤ, i∉F → reducedRank rank p i=0 := by
  intro i hi
  exact Nat.eq_zero_of_le_zero ((reducedRank_le rank p i).trans_eq (hF i hi))

theorem reducedRank_sum_lt (rank : ℤ→ℕ) (p : ℤ) (ip : Fin (rank p)) (F : Finset ℤ)
    (hF : ∀ i : ℤ, i∉F → rank i=0) :
    ∑ i ∈ F, reducedRank rank p i < ∑ i ∈ F, rank i := by
  have hp : p∈F := by
    by_contra hp
    have hz := hF p hp
    have hi := ip.isLt
    omega
  exact Finset.sum_lt_sum (fun i _ => reducedRank_le rank p i) ⟨p,hp,reducedRank_low_lt rank p ip⟩

end
end MaoLuMinimalization
