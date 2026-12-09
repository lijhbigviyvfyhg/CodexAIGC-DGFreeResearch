import MaoLuLocalTilting.Amplitude
import MaoLuLocalTilting.CoordinateStalk

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable (S : Type) [CommRing S]

def twoTermRank (i : ℤ) : ℕ := if i=0 ∨ i=1 then 1 else 0

def twoTermDifferential (a : S) (i j : ℤ) :
    ModuleCat.of S (Fin (twoTermRank i) → S) ⟶ ModuleCat.of S (Fin (twoTermRank j) → S) :=
  if hi : i=0 then if j=1 then
    ModuleCat.ofHom ((LinearMap.proj (⟨0,by simp [twoTermRank,hi]⟩ : Fin (twoTermRank i))).smulRight (fun _ => a))
  else 0 else 0

def twoTermComplex (a : S) : CochainComplex (ModuleCat.{0} S) ℤ where
  X i := ModuleCat.of S (Fin (twoTermRank i) → S)
  d := twoTermDifferential S a
  shape i j hij := by
    dsimp [twoTermDifferential]
    split_ifs with hi hj
    · exact False.elim (hij (by change i+1=j; omega))
    · rfl
    · rfl
  d_comp_d' i j k hij hjk := by
    by_cases hj : j=0
    · have hj' : j≠1 := by omega
      simp [twoTermDifferential,hj',hj]
    · simp [twoTermDifferential,hj]

def twoTermBasis (a : S) (i : ℤ) : Basis (Fin (twoTermRank i)) S ((twoTermComplex S a).X i) :=
  Pi.basisFun S _

theorem twoTerm_isZero_off (a : S) (i : ℤ) (hi0 : i≠0) (hi1 : i≠1) :
    IsZero ((twoTermComplex S a).X i) := by
  have hz : twoTermRank i=0 := by simp [twoTermRank,hi0,hi1]
  letI : IsEmpty (Fin (twoTermRank i)) := by rw [hz]; infer_instance
  letI : Subsingleton (Fin (twoTermRank i) → S) := ⟨fun f g => funext (fun j => isEmptyElim j)⟩
  change IsZero (ModuleCat.of S (Fin (twoTermRank i) → S))
  exact ModuleCat.isZero_of_subsingleton _

theorem twoTerm_minimal (I : Ideal S) (a : S) (ha : a∈I) :
    IsMinimalOverIdeal (twoTermComplex S a) twoTermRank (twoTermBasis S a) I := by
  intro i j x l
  change basisCoordinate (Pi.basisFun S _) l (twoTermDifferential S a i j x) ∈ I
  unfold twoTermDifferential
  split_ifs with hi hj
  · change x ⟨0,by simp [twoTermRank,hi]⟩ * a ∈ I
    exact I.mul_mem_left _ ha
  · change basisCoordinate (Pi.basisFun S _) l 0 ∈ I
    simpa only [map_zero] using I.zero_mem
  · change basisCoordinate (Pi.basisFun S _) l 0 ∈ I
    simpa only [map_zero] using I.zero_mem

def twoTermIndex0 : Fin (twoTermRank 0) := ⟨0,by simp [twoTermRank]⟩
def twoTermIndex1 : Fin (twoTermRank 1) := ⟨0,by simp [twoTermRank]⟩

theorem twoTerm_differential_ne_zero (a : S) (ha : a≠0) : (twoTermComplex S a).d 0 1≠0 := by
  intro hz
  have he := congrArg (fun f : (twoTermComplex S a).X 0⟶(twoTermComplex S a).X 1 =>
    f (fun _ => (1:S)) twoTermIndex1) hz
  have hv : (twoTermComplex S a).d 0 1 (fun _ => (1:S)) twoTermIndex1=a := by
    simp [twoTermComplex,twoTermDifferential]
  exact ha (hv.symm.trans (he.trans (by rfl)))

theorem twoTerm_negative_class_ne_zero (I : Ideal S) (a : S) (ha : a∈I)
    (c : S) (hne : c≠0) (hc : ∀ s ∈ I, c*s=0) :
    (HomotopyCategory.quotient (ModuleCat S) (ComplexShape.up ℤ)).map
      (socleExtremeMap (twoTermComplex S a) twoTermRank (twoTermBasis S a) I
        (twoTerm_minimal S I a ha) 0 1 twoTermIndex0 twoTermIndex1 c hc) ≠ 0 :=
  socleExtremeMap_class_ne_zero _ _ _ _ (twoTerm_minimal S I a ha) 0 1 _ _
    (fun i hi => twoTerm_isZero_off S a i (by omega) (by omega))
    (fun i hi => twoTerm_isZero_off S a i (by omega) (by omega)) c hne hc

theorem twoTerm_not_selforthogonal (I : Ideal S) (a : S) (ha : a∈I)
    (c : S) (hne : c≠0) (hc : ∀ s ∈ I, c*s=0) : ¬HasNoNegativeSelfHom (twoTermComplex S a) := by
  intro hneg
  exact twoTerm_negative_class_ne_zero S I a ha c hne hc ((hneg (-1) (by omega)).elim _ _)

end
end MaoLuLocalTilting
