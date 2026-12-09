import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.ShortComplex.Exact

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
variable {C : Type*} [Category C] [Abelian C]
variable (K N : CochainComplex C ℤ) [∀ i : ℤ, Projective (K.X i)]

theorem acyclicRestrictionExact (p : ℤ) (hN : ∀ i : ℤ, N.ExactAt i) (n : ℕ) :
    ((N.restriction (ComplexShape.embeddingUpIntLE p)).sc' (n+2) (n+1) n).Exact := by
  exact (N.exactAt_iff' (p-((n+2 : ℕ) : ℤ)) (p-((n+1 : ℕ) : ℤ)) (p-(n : ℤ))
    (by simp <;> omega) (by simp <;> omega)).mp (hN _)

def boundedRestrictedNullHomotopy (p : ℤ) (hK : ∀ i : ℤ, p < i → IsZero (K.X i))
    (hN : ∀ i : ℤ, N.ExactAt i) (f : K⟶N) :
    Homotopy (restrictionMap f (ComplexShape.embeddingUpIntLE p)) 0 := by
  let P := K.restriction (ComplexShape.embeddingUpIntLE p)
  let Q := N.restriction (ComplexShape.embeddingUpIntLE p)
  let g : P⟶Q := restrictionMap f (ComplexShape.embeddingUpIntLE p)
  letI (i : ℕ) : Projective (P.X i) := inferInstanceAs (Projective (K.X (p-(i : ℤ))))
  have hS₀ := (N.exactAt_iff' (p-(1 : ℤ)) (p-(0 : ℤ)) (p+1)
    (by simp) (by simp)).mp (hN (p-(0 : ℤ)))
  have hf₀ : g.f 0≫N.d (p-(0 : ℤ)) (p+1)=0 := by
    change f.f (p-(0 : ℤ))≫N.d (p-(0 : ℤ)) (p+1)=0
    rw [f.comm,(hK (p+1) (by omega)).eq_of_tgt (K.d (p-(0 : ℤ)) (p+1)) 0,zero_comp]
  let a : P.X 0⟶Q.X 1 := hS₀.liftFromProjective (g.f 0) hf₀
  have ha : g.f 0=a≫Q.d 1 0 := (hS₀.liftFromProjective_comp (g.f 0) hf₀).symm
  have hz : (g.f 1-P.d 1 0≫a)≫Q.d 1 0=0 := by
    rw [Preadditive.sub_comp,Category.assoc,←ha,g.comm,sub_self]
  let b : P.X 1⟶Q.X 2 := (acyclicRestrictionExact N p hN 0).liftFromProjective (g.f 1-P.d 1 0≫a) hz
  have hbcomp : b≫Q.d 2 1=g.f 1-P.d 1 0≫a :=
    (acyclicRestrictionExact N p hN 0).liftFromProjective_comp (g.f 1-P.d 1 0≫a) hz
  have hb : g.f 1=P.d 1 0≫a+b≫Q.d 2 1 := by
    rw [hbcomp]
    exact ((add_comm (P.d 1 0≫a) (g.f 1-P.d 1 0≫a)).trans (sub_add_cancel _ _)).symm
  apply Homotopy.mkInductive g a ha b hb
  intro n ⟨u,v,w⟩
  have hc : (g.f (n+2)-P.d (n+2) (n+1)≫v)≫Q.d (n+2) (n+1)=0 := by
    rw [Preadditive.sub_comp,Category.assoc,g.comm,w,Preadditive.comp_add,
      ←Category.assoc,P.d_comp_d,zero_comp,zero_add,sub_self]
  let z : P.X (n+2)⟶Q.X (n+3) :=
    (acyclicRestrictionExact N p hN (n+1)).liftFromProjective (g.f (n+2)-P.d (n+2) (n+1)≫v) hc
  have hzcomp : z≫Q.d (n+3) (n+2)=g.f (n+2)-P.d (n+2) (n+1)≫v :=
    (acyclicRestrictionExact N p hN (n+1)).liftFromProjective_comp _ hc
  exact ⟨z,by
    rw [hzcomp]
    exact ((add_comm (P.d (n+2) (n+1)≫v) (g.f (n+2)-P.d (n+2) (n+1)≫v)).trans
      (sub_add_cancel _ _)).symm⟩

end
end MaoLuRetracts
