import MaoLuDG.CohomologyAlgebra

namespace MaoLuDG
noncomputable section
open scoped DirectSum
variable {R : Type} [CommRing R]

def degreeProj (n : ℕ) : PaperAlgebra R →ₗ[R] PaperAlgebra R :=
  GradedAlgebra.proj (degreePiece R (Fin 3)) n

theorem degreeProj_self {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) : degreeProj n x=x :=
  DirectSum.decompose_of_mem_same (degreePiece R (Fin 3)) hx

theorem degreeProj_other {n m : ℕ} {x : PaperAlgebra R} (hx : InDegree m x) (h : m≠n) : degreeProj n x=0 :=
  DirectSum.decompose_of_mem_ne (degreePiece R (Fin 3)) hx h

theorem degreeProj_degree (n : ℕ) (x : PaperAlgebra R) : InDegree n (degreeProj n x) :=
  (DirectSum.decompose (degreePiece R (Fin 3)) x n).property

theorem differential_degreeProj (D : DGData R) (n : ℕ) (x : PaperAlgebra R) :
    D.d (degreeProj n x)=degreeProj (n+1) (D.d x) := by
  have h : D.d.comp (degreeProj n) = (degreeProj (n+1)).comp D.d := by
    apply linear_word_ext
    intro w
    change D.d (degreeProj n (word R w))=degreeProj (n+1) (D.d (word R w))
    by_cases hn : w.length=n
    · subst n
      rw [degreeProj_self (inDegree_word w),degreeProj_self (D.degree (inDegree_word w))]
    · rw [degreeProj_other (inDegree_word w) hn,map_zero,
        degreeProj_other (D.degree (inDegree_word w)) (by omega)]
  exact DFunLike.congr_fun h x

theorem degreeProj_closed (D : DGData R) (n : ℕ) {x : PaperAlgebra R} (hx : D.d x=0) :
    D.d (degreeProj n x)=0 := by rw [differential_degreeProj,hx,map_zero]

theorem homogeneous_cycle_induction (D : DGData R) {P : PaperAlgebra R → Prop}
    (h0 : P 0) (hh : ∀ n x, InDegree n x → D.d x=0 → P x)
    (ha : ∀ x y, P x → P y → P (x+y)) {x : PaperAlgebra R} (hx : D.d x=0) : P x := by
  classical
  have hs : (∑ n ∈ (DirectSum.decompose (degreePiece R (Fin 3)) x).support, degreeProj n x)=x :=
    DirectSum.sum_support_decompose (degreePiece R (Fin 3)) x
  rw [← hs]
  exact Finset.sum_induction (fun n => degreeProj n x) P ha h0
    (fun n _ => hh n _ (degreeProj_degree n x) (degreeProj_closed D n hx))

theorem closedClass_eq_iff (D : DGData R) (x y : PaperAlgebra R) (hx : D.d x=0) (hy : D.d y=0) :
    closedClass D x hx=closedClass D y hy ↔ x-y ∈ LinearMap.range D.d := Ideal.Quotient.eq

@[simp] theorem closedClass_add (D : DGData R) (x y : PaperAlgebra R)
    (hx : D.d x=0) (hy : D.d y=0) :
    closedClass D (x+y) (by simp [map_add,hx,hy])=closedClass D x hx+closedClass D y hy :=
  map_add (cohomologyMk D) ⟨x,hx⟩ ⟨y,hy⟩

@[simp] theorem closedClass_smul (D : DGData R) (r : R) (x : PaperAlgebra R) (hx : D.d x=0) :
    closedClass D (r • x) (by simp [map_smul,hx])=r • closedClass D x hx :=
  map_smul (cohomologyMk D) r ⟨x,hx⟩

@[simp] theorem closedClass_mul (D : DGData R) (x y : PaperAlgebra R)
    (hx : D.d x=0) (hy : D.d y=0) :
    closedClass D (x*y) (by simp [D.leibniz,hx,hy])=closedClass D x hx*closedClass D y hy :=
  map_mul (cohomologyMk D) ⟨x,hx⟩ ⟨y,hy⟩

theorem closedClass_normal (D : DGData R) (x z : PaperAlgebra R)
    (hx : D.d x=0) (hz : D.d z=0) (r : R) (v : PaperAlgebra R) (h : x=r • z+D.d v) :
    closedClass D x hx=r • closedClass D z hz := by
  rw [← closedClass_smul]
  apply (closedClass_eq_iff D _ _ _ _).mpr
  exact ⟨v,by rw [h]; abel⟩

end
end MaoLuDG
