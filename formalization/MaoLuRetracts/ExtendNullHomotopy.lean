import MaoLuRetracts.HalfLineHomotopy

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {C : Type*} [Category C] [Preadditive C]
variable {K N : CochainComplex C ℤ} (p : ℤ)

def nullHomotopyOfRestricted (f : K⟶N) (hK : ∀ i : ℤ, p < i → IsZero (K.X i))
    (h : Homotopy (restrictionMap f (ComplexShape.embeddingUpIntLE p)) 0) : Homotopy f 0 := by
  let s (i j : ℤ) (_ : (ComplexShape.up ℤ).Rel j i) : K.X i⟶N.X j :=
    halfLineHomotopyMap (f := f) (g := 0) p h i j
  have hs : Homotopy.nullHomotopicMap' s=f := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : p < i
    · exact (hK i hi).eq_of_src _ _
    · obtain ⟨n,hn⟩ : ∃ n : ℕ, i=p-(n : ℤ) := ⟨(p-i).toNat,by omega⟩
      rcases n with _ | n
      · subst i
        let q : ℤ := p-((0 : ℕ) : ℤ)
        have hm : q-1=p-((1 : ℕ) : ℤ) := by dsimp only [q]; omega
        rw [Homotopy.nullHomotopicMap'_f
          (show (ComplexShape.up ℤ).Rel (q-1) q from by change q-1+1=q; omega)
          (show (ComplexShape.up ℤ).Rel q (q+1) from rfl)]
        dsimp only [s]
        rw [(hK (q+1) (by dsimp only [q]; omega)).eq_of_tgt (K.d q (q+1)) 0,
          zero_comp,zero_add,hm,halfLineHomotopyMap_on (f := f) (g := 0) p h 0 1]
        have hc := h.comm 0
        rw [Homotopy.dNext_zero_chainComplex,
          prevD_eq h.hom (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at hc
        simpa only [zero_add,zero_f,add_zero,restrictionMap_f,restriction_d,
          ComplexShape.embeddingUpIntLE_f] using hc.symm
      · subst i
        let i : ℤ := p-((n+1 : ℕ) : ℤ)
        have hp : i+1=p-(n : ℤ) := by dsimp only [i]; omega
        have hm : i-1=p-((n+2 : ℕ) : ℤ) := by dsimp only [i]; omega
        rw [Homotopy.nullHomotopicMap'_f
          (show (ComplexShape.up ℤ).Rel (i-1) i from by change i-1+1=i; omega)
          (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)]
        dsimp only [s]
        change K.d i (i+1)≫halfLineHomotopyMap (f := f) (g := 0) p h (i+1) i+
          halfLineHomotopyMap (f := f) (g := 0) p h i (i-1)≫N.d (i-1) i=f.f i
        rw [hp,hm,halfLineHomotopyMap_on (f := f) (g := 0) p h n (n+1),halfLineHomotopyMap_on (f := f) (g := 0) p h (n+1) (n+2)]
        have hc := h.comm (n+1)
        rw [Homotopy.dNext_succ_chainComplex,
          prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl)] at hc
        simpa only [zero_f,add_zero,restrictionMap_f,restriction_d,
          ComplexShape.embeddingUpIntLE_f] using hc.symm
  exact hs ▸ Homotopy.nullHomotopy' s

end
end MaoLuRetracts
