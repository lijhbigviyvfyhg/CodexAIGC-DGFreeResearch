import MaoLuCY.FlipCoordinates
import MaoLuCY.FiniteMatrices

namespace MaoLuCY
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 250000

theorem flip_d (A : DGAlgebra.Algebra R) (q : ℤ) (v : (enveloping A A).X.X q) :
    (braidMap A.X A.X).f (q+1) ((enveloping A A).X.d q (q+1) v)=
      (enveloping A A).X.d q (q+1) ((braidMap A.X A.X).f q v) :=
  congrArg (fun f : (A.X ⊗ A.X).X q ⟶ (A.X ⊗ A.X).X (q+1) => f v)
    ((braidMap A.X A.X).comm q (q+1)).symm

theorem flip_regularRightOperator_odd (A : DGAlgebra.Algebra R) (x : A.X.X 1)
    (q : ℤ) (v : (enveloping A A).X.X q) :
    (braidMap A.X A.X).f (q+1)
      ((regularRightOperator (enveloping A A) 1 (oddDifference A x)).val.v q (q+1) rfl v)=
      -mulElem (enveloping A A) 1 q (q+1) (by omega) (oddDifference A x)
        ((braidMap A.X A.X).f q v) := by
  rw [regularRightOperator_v,module_map_units,envelopingFlip_mulElem,
    envelopingFlip_oddDifference,mulElem_neg_left]
  simp only [one_mul,mul_one,smul_neg,smul_smul,Int.units_mul_self,one_smul]

theorem pairSource_d {E : DGAlgebra.Algebra R} (c : MaurerPair E) (q : ℤ)
    (v : Fin 3 → E.X.X q) (j : Fin 3) :
    (pairCellData c).source.X.d q (q+1) v j=
      ![(regularModule E).X.d q (q+1) (v 0)+
          ((regularRightOperator E 1 c.z).val.v q (q+1) rfl (v 1)+
           (regularRightOperator E 1 c.a).val.v q (q+1) rfl (v 2)),
        (regularModule E).X.d q (q+1) (v 1)+(regularRightOperator E 1 c.z).val.v q (q+1) rfl (v 2),
        (regularModule E).X.d q (q+1) (v 2)] j := by
  change ((twistComplex (regularVectorModule E 3)
    (vectorPerturbation3 E (regularRightOperator E 1 c.z) (regularRightOperator E 1 c.a))
      (vectorPerturbation3_MC (operatorMaurerPair c))).d q (q+1) v) j=_
  rw [twistComplex_d]
  change ((regularVectorModule E 3).X.d q (q+1) v+
    (vectorPerturbation3 E (regularRightOperator E 1 c.z) (regularRightOperator E 1 c.a)).val.v
      q (q+1) rfl v) j=_
  rw [vectorPerturbation3_v]
  fin_cases j
  · rfl
  · rfl
  · change (regularModule E).X.d q (q+1) (v 2)+0=_
    exact add_zero _

theorem tripleSource_d {E : DGAlgebra.Algebra R} (c : MaurerTriple E) (q : ℤ)
    (v : Fin 4 → E.X.X q) (j : Fin 4) :
    (tripleCellData c).source.X.d q (q+1) v j=
      ![(regularModule E).X.d q (q+1) (v 0)+
          ((regularRightOperator E 1 c.z).val.v q (q+1) rfl (v 1)+
           (regularRightOperator E 1 c.a).val.v q (q+1) rfl (v 2)+
           (regularRightOperator E 1 c.b).val.v q (q+1) rfl (v 3)),
        (regularModule E).X.d q (q+1) (v 1)+
          ((regularRightOperator E 1 c.z).val.v q (q+1) rfl (v 2)+
           (regularRightOperator E 1 c.a).val.v q (q+1) rfl (v 3)),
        (regularModule E).X.d q (q+1) (v 2)+(regularRightOperator E 1 c.z).val.v q (q+1) rfl (v 3),
        (regularModule E).X.d q (q+1) (v 3)] j := by
  change ((twistComplex (regularVectorModule E 4)
    (vectorPerturbation4 E (regularRightOperator E 1 c.z) (regularRightOperator E 1 c.a)
      (regularRightOperator E 1 c.b))
      (vectorPerturbation4_MC (operatorMaurerTriple c))).d q (q+1) v) j=_
  rw [twistComplex_d]
  change ((regularVectorModule E 4).X.d q (q+1) v+
    (vectorPerturbation4 E (regularRightOperator E 1 c.z) (regularRightOperator E 1 c.a)
      (regularRightOperator E 1 c.b)).val.v q (q+1) rfl v) j=_
  rw [vectorPerturbation4_v]
  fin_cases j
  · rfl
  · rfl
  · rfl
  · change (regularModule E).X.d q (q+1) (v 3)+0=_
    exact add_zero _

end
end MaoLuCY
