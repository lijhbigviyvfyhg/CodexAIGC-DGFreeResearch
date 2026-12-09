import MaoLuResolution.FiniteSemiFree

namespace MaoLuResolution
open MaoLuDG
open scoped DirectSum
noncomputable section
variable {R : Type} [CommRing R] {n : ℕ}

def cell (i : Fin n) : A R →ₗ[R] F R n where
  toFun a := Pi.single i a
  map_add' a b := by funext j; by_cases h : i=j <;> simp [Pi.single_apply,h]
  map_smul' r a := by funext j; by_cases h : i=j <;> simp [Pi.single_apply,h]

theorem cell_degree (i : Fin n) {q : ℕ} {a : A R} (ha : InDegree q a) : VectorDegree q (cell i a) := by
  intro j
  by_cases h : j=i
  · subst j; simpa [cell] using ha
  · simpa [cell,Pi.single_apply,h,Ne.symm h] using (inDegree_zero (R:=R) (L:=Fin 3) q)

theorem cell_sum (v : F R n) : (∑ i : Fin n, cell i (v i))=v := by
  funext j
  simp [cell,Finset.sum_apply,Pi.single_apply]

theorem vector_induction {P : F R n → Prop} (h0 : P 0)
    (hw : ∀ i w, P (cell i (word R w))) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (r : R) x, P x → P (r • x)) (v : F R n) : P v := by
  have hcell (i : Fin n) (a : A R) : P (cell i a) := by
    refine word_induction (P:=fun a => P (cell i a)) (by simpa using h0) (hw i) ?_ ?_ a
    · intro x y hx hy; simpa using ha _ _ hx hy
    · intro r x hx; simpa using hs r _ hx
  rw [← cell_sum v]
  exact Finset.sum_induction _ P ha h0 (fun i _ => hcell i (v i))

theorem cell_word_ext {M : Type} [AddCommGroup M] [Module R M] {f g : F R n →ₗ[R] M}
    (h : ∀ i w, f (cell i (word R w))=g (cell i (word R w))) : f=g := by
  apply LinearMap.ext
  intro v
  refine vector_induction (P:=fun v => f v=g v) (by simp) h ?_ ?_ v
  · intro x y hx hy; simp [hx,hy]
  · intro r x hx; simp [hx]

def vectorProj (q : ℕ) : F R n →ₗ[R] F R n where
  toFun v i := degreeProj q (v i)
  map_add' v w := by funext i; exact map_add (degreeProj q) (v i) (w i)
  map_smul' r v := by funext i; exact map_smul (degreeProj q) r (v i)

theorem vectorProj_self {q : ℕ} {v : F R n} (hv : VectorDegree q v) : vectorProj q v=v := by
  funext i; exact degreeProj_self (hv i)

theorem vectorProj_other {p q : ℕ} {v : F R n} (hv : VectorDegree p v) (h : p≠q) : vectorProj q v=0 := by
  funext i; exact degreeProj_other (hv i) h

theorem vectorProj_degree (q : ℕ) (v : F R n) : VectorDegree q (vectorProj q v) :=
  fun i => degreeProj_degree q (v i)

theorem delta_vectorProj {D : DGData R} (S : FiniteSemiFree D n) (q : ℕ) (v : F R n) :
    S.delta (vectorProj q v)=vectorProj (q+1) (S.delta v) := by
  have h : S.delta.comp (vectorProj q)=(vectorProj (q+1)).comp S.delta := by
    apply cell_word_ext
    intro i w
    change S.delta (vectorProj q (cell i (word R w)))=vectorProj (q+1) (S.delta (cell i (word R w)))
    have hd:=cell_degree i (inDegree_word (R:=R) w)
    by_cases hq : w.length=q
    · subst q
      rw [vectorProj_self hd,vectorProj_self (S.degree hd)]
    · rw [vectorProj_other hd hq,map_zero,vectorProj_other (S.degree hd) (by omega)]
  exact DFunLike.congr_fun h v

def vectorSupport (v : F R n) : Finset ℕ := by
  classical
  exact Finset.univ.biUnion (fun i => (DirectSum.decompose (degreePiece R (Fin 3)) (v i)).support)

theorem sum_vectorProj (v : F R n) : (∑ q ∈ vectorSupport v, vectorProj q v)=v := by
  classical
  funext i
  simp only [Finset.sum_apply]
  change (∑ q ∈ vectorSupport v, degreeProj q (v i))=v i
  have hs : (DirectSum.decompose (degreePiece R (Fin 3)) (v i)).support ⊆ vectorSupport v := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩
  calc
    _ = ∑ q ∈ (DirectSum.decompose (degreePiece R (Fin 3)) (v i)).support, degreeProj q (v i) := by
      symm
      apply Finset.sum_subset hs
      intro q _ hq
      have hzero := DFinsupp.not_mem_support_iff.mp hq
      change (DirectSum.decompose (degreePiece R (Fin 3)) (v i) q).val=0
      rw [hzero]
      rfl
    _ = _ := DirectSum.sum_support_decompose (degreePiece R (Fin 3)) (v i)

theorem homogeneous_cycle_induction {D : DGData R} (S : FiniteSemiFree D n) {P : F R n → Prop}
    (h0 : P 0) (hh : ∀ q v, VectorDegree q v → S.delta v=0 → P v)
    (ha : ∀ v w, P v → P w → P (v+w)) {v : F R n} (hv : S.delta v=0) : P v := by
  rw [← sum_vectorProj v]
  apply Finset.sum_induction _ P ha h0
  intro q _
  apply hh q _ (vectorProj_degree _ _)
  rw [delta_vectorProj,hv,map_zero]

end
end MaoLuResolution
