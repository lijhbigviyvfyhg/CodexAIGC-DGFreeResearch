import MaoLuFreeDiagonal.GenericLeading
import MaoLuFreeDiagonal.NativeCut

namespace MaoLuFreeDiagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuCY
noncomputable section
variable (R : Type) [CommRing R]
set_option maxHeartbeats 250000

abbrev A2 := dgAlgebra (data2 R)
abbrev E2 := enveloping (A2 R) (A2 R)
abbrev P2 := diagonalCandidate2 R

abbrev generatorOperator (p q : ℤ) (h : p+1=q) (g : Fin 3) : (E2 R).X.X p →ₗ[R] (E2 R).X.X q :=
  oddLinear (E2 R) (oddDifference (A2 R) (paperGenerator (data2 R) g)) p q h

def formVector (p : ℤ) : (Fin 3 → (E2 R).X.X p) →ₗ[R] (P2 R).X.X p where
  toFun w := ![0,w 2,w 0,w 1]
  map_add' v w := by
    funext j
    fin_cases j
    · change (0 : (E2 R).X.X p)=0+0
      exact (add_zero _).symm
    · rfl
    · rfl
    · rfl
  map_smul' r v := by
    funext j
    fin_cases j
    · change (0 : (E2 R).X.X p)=r • 0
      exact (smul_zero _).symm
    · rfl
    · rfl
    · rfl

def tailCoefficients (p : ℤ) : (P2 R).X.X p →ₗ[R] (Fin 3 → (E2 R).X.X p) where
  toFun v := ![v 2,v 3,v 1]
  map_add' v w := by funext j; fin_cases j <;> rfl
  map_smul' r v := by funext j; fin_cases j <;> rfl

theorem tailCoefficients_zero (p : ℤ) (v : (P2 R).X.X p) : tailCoefficients R p v 0=v 2 := rfl
theorem tailCoefficients_one (p : ℤ) (v : (P2 R).X.X p) : tailCoefficients R p v 1=v 3 := rfl
theorem tailCoefficients_two (p : ℤ) (v : (P2 R).X.X p) : tailCoefficients R p v 2=v 1 := rfl

theorem formVector_first (p : ℤ) (w : Fin 3 → (E2 R).X.X p) : formVector R p w 0=0 := rfl

theorem tail_form (p : ℤ) (w : Fin 3 → (E2 R).X.X p) : tailCoefficients R p (formVector R p w)=w := by
  funext j
  fin_cases j <;> rfl

theorem form_tail (p : ℤ) (v : (P2 R).X.X p) (h : v 0=0) : formVector R p (tailCoefficients R p v)=v := by
  funext j
  fin_cases j
  · exact h.symm
  · rfl
  · rfl
  · rfl

theorem a2_d_leading (p q : ℤ) (h : p+1=q) (v : (P2 R).X.X p) :
    (P2 R).X.d p q v 0=(E2 R).X.d p q (v 0)+
      nativeSignedBoundary (data2 R) p q h (tailCoefficients R p v) := by
  obtain rfl : q=p+1 := h.symm
  have hd := tripleSource_first (diagonalCoefficients2 R) p (p+1) rfl
    (show Fin 4 → (E2 R).X.X p from v)
  rw [diagonalCoefficients2_z,diagonalCoefficients2_a,diagonalCoefficients2_b] at hd
  refine hd.trans ?_
  rw [nativeSignedBoundary_eq_oddLinear]
  simp only [Fin.sum_univ_three,tailCoefficients_zero,tailCoefficients_one,tailCoefficients_two]
  abel

theorem form_d_leading (p q : ℤ) (h : p+1=q) (w : Fin 3 → (E2 R).X.X p) :
    (P2 R).X.d p q (formVector R p w) 0=nativeSignedBoundary (data2 R) p q h w := by
  rw [a2_d_leading R p q h,formVector_first,map_zero,zero_add,tail_form]

theorem leading_zero_injective (p : ℤ) (v : (P2 R).X.X p) (hv : v 0=0)
    (hd : (P2 R).X.d p (p+1) v 0=0) : v=0 := by
  rw [a2_d_leading R p (p+1) rfl,hv,map_zero,zero_add] at hd
  have ht : tailCoefficients R p v=0 := nativeSignedBoundary_injective (data2 R) p (p+1) rfl
    (hd.trans (map_zero _).symm)
  exact (form_tail R p v hv).symm.trans (by rw [ht,map_zero])

end
end MaoLuFreeDiagonal
