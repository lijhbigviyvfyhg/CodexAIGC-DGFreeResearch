import MaoLuA1Diagonal.UniversalAugmentation

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuCY MaoLuFreeDiagonal
open CochainComplex.HomComplex
noncomputable section
def cochainLinear {R : Type} [CommRing R] (E : DGAlgebra.Algebra R)
    (γ : aLinearCochains (regularModule E) (regularModule E) 1) (p q : ℤ) (h : p+1=q) :
    E.X.X p →ₗ[R] E.X.X q := (γ.val.v p q h).hom

theorem universalSource_first {R : Type} [CommRing R] (E : DGAlgebra.Algebra R)
    (c : OperatorMaurerPair E) (b : aLinearCochains (regularModule E) (regularModule E) 1)
    (hb : δ 1 2 b.val+b.val.comp (n₁₂:=2) b.val (by omega)=0)
    (p q : ℤ) (h : p+1=q) (v : Fin 4 → E.X.X p) :
    (universalModule E c b hb).X.d p q v 0=E.X.d p q (v 0)+
      cochainLinear E c.z p q h (v 1)+cochainLinear E c.a p q h (v 2)+cochainLinear E b p q h (v 3) :=
  congrFun (universalModule_d E c b hb p q h v) 0

theorem a1_z_linear {R : Type} [CommRing R] (p q : ℤ) (h : p+1=q) :
    cochainLinear (E1 R) (a1PairOperators R).z p q h=
      oddLinear (E1 R) (oddDifference (A1 R) (paperGenerator (data1 R) 2)) p q h := rfl

theorem a1_a_linear {R : Type} [CommRing R] (p q : ℤ) (h : p+1=q) :
    cochainLinear (E1 R) (a1PairOperators R).a p q h=
      oddLinear (E1 R) (oddDifference (A1 R) (paperGenerator (data1 R) 0)) p q h := rfl

theorem a1_b_linear {R : Type} [CommRing R] (p q : ℤ) (h : p+1=q) :
    cochainLinear (E1 R) (a1BOperator R) p q h=
      oddLinear (E1 R) (oddDifference (A1 R) (paperGenerator (data1 R) 1)) p q h := rfl

theorem diagonalCoefficients1_z (R : Type) [CommRing R] : (diagonalCoefficients1 R).z=
    oddDifference (A1 R) (paperGenerator (data1 R) 2) := rfl

theorem diagonalCoefficients1_a (R : Type) [CommRing R] : (diagonalCoefficients1 R).a=
    oddDifference (A1 R) (paperGenerator (data1 R) 0) := rfl

variable (R : Type) [CommRing R]
set_option maxHeartbeats 250000

def universalForm (p : ℤ) : (Fin 3 → (E1 R).X.X p) →ₗ[R] (U1 R).X.X p where
  toFun w := ![0,w 2,w 0,w 1]
  map_add' v w := by
    funext j
    fin_cases j
    · change (0 : (E1 R).X.X p)=0+0
      exact (add_zero _).symm
    · rfl
    · rfl
    · rfl
  map_smul' r v := by
    funext j
    fin_cases j
    · change (0 : (E1 R).X.X p)=r • 0
      exact (smul_zero _).symm
    · rfl
    · rfl
    · rfl

def universalTail (p : ℤ) : (U1 R).X.X p →ₗ[R] (Fin 3 → (E1 R).X.X p) where
  toFun v := ![v 2,v 3,v 1]
  map_add' v w := by funext j; fin_cases j <;> rfl
  map_smul' r v := by funext j; fin_cases j <;> rfl

theorem universalTail_zero (p : ℤ) (v : (U1 R).X.X p) : universalTail R p v 0=v 2 := rfl
theorem universalTail_one (p : ℤ) (v : (U1 R).X.X p) : universalTail R p v 1=v 3 := rfl
theorem universalTail_two (p : ℤ) (v : (U1 R).X.X p) : universalTail R p v 2=v 1 := rfl

theorem universalForm_first (p : ℤ) (w : Fin 3 → (E1 R).X.X p) : universalForm R p w 0=0 := rfl

theorem universalTail_form (p : ℤ) (w : Fin 3 → (E1 R).X.X p) : universalTail R p (universalForm R p w)=w := by
  funext j
  fin_cases j <;> rfl

theorem universalForm_tail (p : ℤ) (v : (U1 R).X.X p) (h : v 0=0) : universalForm R p (universalTail R p v)=v := by
  funext j
  fin_cases j
  · exact h.symm
  · rfl
  · rfl
  · rfl

theorem u1_d_leading (p q : ℤ) (h : p+1=q) (v : (U1 R).X.X p) :
    (U1 R).X.d p q v 0=(E1 R).X.d p q (v 0)+
      nativeSignedBoundary (data1 R) p q h (universalTail R p v) := by
  obtain rfl : q=p+1 := h.symm
  have hd := universalSource_first (E1 R) (a1PairOperators R) (a1BOperator R)
    (singleTwist_MC (E1 R) (bDifference R) (bDifference_square R)) p (p+1) rfl
    (show Fin 4 → (E1 R).X.X p from v)
  rw [a1_z_linear,a1_a_linear,a1_b_linear] at hd
  refine hd.trans ?_
  rw [nativeSignedBoundary_eq_oddLinear]
  simp only [Fin.sum_univ_three,universalTail_zero,universalTail_one,universalTail_two]
  abel

theorem u1_form_d_leading (p q : ℤ) (h : p+1=q) (w : Fin 3 → (E1 R).X.X p) :
    (U1 R).X.d p q (universalForm R p w) 0=nativeSignedBoundary (data1 R) p q h w := by
  rw [u1_d_leading R p q h,universalForm_first,map_zero,zero_add,universalTail_form]

theorem u1_leading_zero_injective (p : ℤ) (v : (U1 R).X.X p) (hv : v 0=0)
    (hd : (U1 R).X.d p (p+1) v 0=0) : v=0 := by
  rw [u1_d_leading R p (p+1) rfl,hv,map_zero,zero_add] at hd
  have ht : universalTail R p v=0 := nativeSignedBoundary_injective (data1 R) p (p+1) rfl
    (hd.trans (map_zero _).symm)
  exact (universalForm_tail R p v hv).symm.trans (by rw [ht,map_zero])

end
end MaoLuA1Diagonal
