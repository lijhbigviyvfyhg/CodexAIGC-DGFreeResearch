import MaoLuLocalTilting.MinimalNormalForm

namespace MaoLuLocalTilting
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
noncomputable section
variable {S : Type} [CommRing S] [Nontrivial S]
variable (K : CochainComplex (ModuleCat.{0} S) ℤ) (rank : ℤ → ℕ)
  (b : ∀ i : ℤ, Basis (Fin (rank i)) S (K.X i))
include b

theorem component_isZero_of_rank_zero (i : ℤ) (hi : rank i=0) : IsZero (K.X i) := by
  letI : Subsingleton (K.X i) := ⟨fun x y => basisCoordinate_ext (b i) (fun j => by
    have hj := j.isLt
    omega)⟩
  exact ModuleCat.isZero_of_subsingleton _

theorem exists_extreme_degrees (hfinite : Set.Finite (Function.support rank))
    (hnonempty : ∃ i, rank i≠0) :
    ∃ p q : ℤ, p≤q ∧ Nonempty (Fin (rank p)) ∧ Nonempty (Fin (rank q)) ∧
      (∀ i : ℤ, i < p → IsZero (K.X i)) ∧ (∀ i : ℤ, q < i → IsZero (K.X i)) := by
  classical
  let s := hfinite.toFinset
  have hmem (i : ℤ) : i∈s ↔ rank i≠0 := by simp [s,Function.mem_support]
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hnonempty
    exact ⟨i,(hmem i).2 hi⟩
  let p := s.min' hs
  let q := s.max' hs
  have hp : p∈s := s.min'_mem hs
  have hq : q∈s := s.max'_mem hs
  have hrp : 0 < rank p := Nat.pos_of_ne_zero ((hmem p).1 hp)
  have hrq : 0 < rank q := Nat.pos_of_ne_zero ((hmem q).1 hq)
  refine ⟨p,q,?_,⟨⟨0,hrp⟩⟩,⟨⟨0,hrq⟩⟩,?_,?_⟩
  · exact s.min'_le q hq
  · intro i hi
    apply component_isZero_of_rank_zero K rank b i
    by_contra he
    have he' := s.min'_le i ((hmem i).2 he)
    omega
  · intro i hi
    apply component_isZero_of_rank_zero K rank b i
    by_contra he
    have he' := s.le_max' i ((hmem i).2 he)
    omega

theorem finite_minimal_stalk_normal_form (hfinite : Set.Finite (Function.support rank))
    (hnonempty : ∃ i, rank i≠0) (I : Ideal S) (hmin : IsMinimalOverIdeal K rank b I)
    (c : S) (hne : c≠0) (hc : ∀ a ∈ I, c*a=0)
    (hneg : HasNoNegativeSelfHom K) (hcomm : HasCommutativeHomotopyEnd K) :
    ∃ p : ℤ, Nonempty (K ≅ (single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S)) := by
  obtain ⟨p,q,hpq,⟨ip⟩,⟨iq⟩,hlo,hhi⟩ := exists_extreme_degrees K rank b hfinite hnonempty
  exact ⟨p,⟨minimalStalkIso K rank b I hmin p q hpq ip iq hlo hhi c hne hc hneg hcomm⟩⟩

end
end MaoLuLocalTilting
