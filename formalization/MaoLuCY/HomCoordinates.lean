import MaoLuDual.FiniteCellProjective
import MaoLuDual.HomRightAction

namespace MaoLuCY
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]

theorem homogeneousAction_regular (E : DGAlgebra.Algebra R) (i j q : ℤ) (h : i+j=q)
    (a : E.X.X i) (b : E.X.X j) :
    homogeneousAction (regularModule E) i j q h a b=mulElem E i j q h a b := rfl

theorem successor_sign_mul (q : ℤ) : (q+1).negOnePow*q.negOnePow= -1 := by
  rw [← Int.negOnePow_add]
  change (q+1+q).negOnePow=(1:ℤ).negOnePow
  rw [Int.negOnePow_eq_iff]
  exact ⟨q,by ring⟩

/-- The full internal Hom differential in any degree-zero finite semibasis. -/
theorem finiteHom_d_evaluate {E : DGAlgebra.Algebra R} {n : ℕ}
    (S : FiniteCellData E n) (q : ℤ)
    (f : aLinearCochains S.source (regularModule E) q) (j : Fin n) :
    S.evaluateBasis (regularModule E) (q+1)
        (moduleHomDifferential S.source (regularModule E) q (q+1) f) j=
      E.X.d q (q+1) (S.evaluateBasis (regularModule E) q f j)-
        ∑ t : Fin n, mulElem E 1 q (q+1) (by omega)
          (S.source.X.d 0 1 (regularVectorBasis E n j) t)
          (S.evaluateBasis (regularModule E) q f t) := by
  rw [S.differential_evaluate (regularModule E) q (q+1) rfl]
  have hv := S.fromBasis_v (regularModule E) q 1 (q+1) (by omega)
    (S.evaluateBasis (regularModule E) q f)
    (S.source.X.d 0 1 (regularVectorBasis E n j))
  rw [S.from_evaluateBasis] at hv
  rw [hv]
  simp only [mul_one,homogeneousAction_regular,smul_smul,successor_sign_mul,
    Units.neg_smul,one_smul,sub_eq_add_neg]
  rfl

end
end MaoLuCY
