import MaoLuExact

namespace MaoLuFreeDiagonal
open MaoLuDG MaoLuResolution MaoLuExt
noncomputable section
variable {R : Type} [CommRing R]

def homogeneousWord (R : Type) [CommRing R] (w : List (Fin 3)) (q : ℤ)
    (h : (w.length : ℤ)=q) : zAlgPiece R q :=
  ⟨word R w,by
    obtain rfl : q=(w.length:ℤ) := h.symm
    exact (zDegree_nat w.length _).2 (inDegree_word w)⟩

@[simp] theorem homogeneousWord_val (w : List (Fin 3)) (q : ℤ) (h : (w.length:ℤ)=q) :
    (homogeneousWord R w q h).val=word R w := rfl

/-- Homogeneous induction uses actual free words, including vanishing negative pieces. -/
theorem homogeneous_word_induction (q : ℤ) (P : zAlgPiece R q → Prop)
    (h0 : P 0)
    (hw : ∀ w : List (Fin 3), ∀ h : (w.length:ℤ)=q, P (homogeneousWord R w q h))
    (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : R) x, P x → P (r • x)) (x : zAlgPiece R q) : P x := by
  by_cases hq : q<0
  · have hx : x=0 := Subtype.ext (x.property.2 hq)
    rw [hx]
    exact h0
  have hn : (q.toNat : ℤ)=q := by omega
  have hp : ∃ h : ZDegree q x.val, P ⟨x.val,h⟩ := by
    refine inDegree_induction (P:=fun a => ∃ h : ZDegree q a, P ⟨a,h⟩)
      ⟨zDegree_zero q,h0⟩ ?_ ?_ ?_ x.property.1
    · intro w hlen
      have hz : (w.length:ℤ)=q := by omega
      exact ⟨(homogeneousWord R w q hz).property,hw w hz⟩
    · intro a b hap hbp
      obtain ⟨hah,hpa⟩ := hap
      obtain ⟨hbh,hpb⟩ := hbp
      exact ⟨zDegree_add hah hbh,ha ⟨a,hah⟩ ⟨b,hbh⟩ hpa hpb⟩
    · intro r a hap
      obtain ⟨hah,hpa⟩ := hap
      exact ⟨zDegree_smul r hah,hs r ⟨a,hah⟩ hpa⟩
  exact hp.choose_spec

end
end MaoLuFreeDiagonal
