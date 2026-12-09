import MaoLuCY.HomCoordinates
import MaoLuDual.FiniteTwisted

namespace MaoLuCY
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {E : DGAlgebra.Algebra R}

theorem regularRightOperator_unit (E : DGAlgebra.Algebra R) (x : E.X.X 1) :
    (regularRightOperator E 1 x).val.v 0 1 (by omega) (unitElem E)=x := by
  rw [regularRightOperator_v]
  simp only [mul_zero,Int.negOnePow_zero,one_smul,mulElem_unit_left]

abbrev pairCellData (c : MaurerPair E) : FiniteCellData E 3 :=
  finiteCellData3 (operatorMaurerPair c)

abbrev tripleCellData (c : MaurerTriple E) : FiniteCellData E 4 :=
  finiteCellData4 (operatorMaurerTriple c)

def pairMatrix (c : MaurerPair E) : Fin 3 → Fin 3 → E.X.X 1 :=
  ![![0,0,0],![c.z,0,0],![c.a,c.z,0]]

def tripleMatrix (c : MaurerTriple E) : Fin 4 → Fin 4 → E.X.X 1 :=
  ![![0,0,0,0],![c.z,0,0,0],![c.a,c.z,0,0],![c.b,c.a,c.z,0]]

theorem pairCellData_basis_d (c : MaurerPair E) (j : Fin 3) :
    (pairCellData c).source.X.d 0 1 (regularVectorBasis E 3 j)=pairMatrix c j := by
  rw [FiniteCellData.basis_d]
  change (vectorPerturbation3 E (regularRightOperator E 1 c.z)
    (regularRightOperator E 1 c.a)).val.v 0 1 (by omega) (regularVectorBasis E 3 j)=_
  rw [vectorPerturbation3_v]
  funext t
  fin_cases j <;> fin_cases t <;>
    simp [regularVectorBasis,pairMatrix]
  all_goals exact regularRightOperator_unit E _

theorem tripleCellData_basis_d (c : MaurerTriple E) (j : Fin 4) :
    (tripleCellData c).source.X.d 0 1 (regularVectorBasis E 4 j)=tripleMatrix c j := by
  rw [FiniteCellData.basis_d]
  change (vectorPerturbation4 E (regularRightOperator E 1 c.z)
    (regularRightOperator E 1 c.a) (regularRightOperator E 1 c.b)).val.v 0 1 (by omega)
      (regularVectorBasis E 4 j)=_
  rw [vectorPerturbation4_v]
  funext t
  fin_cases j <;> fin_cases t <;>
    simp [regularVectorBasis,tripleMatrix]
  all_goals exact regularRightOperator_unit E _

theorem pairHom_d_evaluate (c : MaurerPair E) (q : ℤ)
    (f : aLinearCochains (pairCellData c).source (regularModule E) q) (j : Fin 3) :
    (pairCellData c).evaluateBasis (regularModule E) (q+1)
      (moduleHomDifferential (pairCellData c).source (regularModule E) q (q+1) f) j=
      ![E.X.d q (q+1) ((pairCellData c).evaluateBasis (regularModule E) q f 0),
        E.X.d q (q+1) ((pairCellData c).evaluateBasis (regularModule E) q f 1)-
          mulElem E 1 q (q+1) (by omega) c.z ((pairCellData c).evaluateBasis (regularModule E) q f 0),
        E.X.d q (q+1) ((pairCellData c).evaluateBasis (regularModule E) q f 2)-
          (mulElem E 1 q (q+1) (by omega) c.a ((pairCellData c).evaluateBasis (regularModule E) q f 0)+
           mulElem E 1 q (q+1) (by omega) c.z ((pairCellData c).evaluateBasis (regularModule E) q f 1))] j := by
  rw [finiteHom_d_evaluate,pairCellData_basis_d]
  fin_cases j <;> simp [Fin.sum_univ_three,pairMatrix]

theorem tripleHom_d_evaluate (c : MaurerTriple E) (q : ℤ)
    (f : aLinearCochains (tripleCellData c).source (regularModule E) q) (j : Fin 4) :
    (tripleCellData c).evaluateBasis (regularModule E) (q+1)
      (moduleHomDifferential (tripleCellData c).source (regularModule E) q (q+1) f) j=
      ![E.X.d q (q+1) ((tripleCellData c).evaluateBasis (regularModule E) q f 0),
        E.X.d q (q+1) ((tripleCellData c).evaluateBasis (regularModule E) q f 1)-
          mulElem E 1 q (q+1) (by omega) c.z ((tripleCellData c).evaluateBasis (regularModule E) q f 0),
        E.X.d q (q+1) ((tripleCellData c).evaluateBasis (regularModule E) q f 2)-
          (mulElem E 1 q (q+1) (by omega) c.a ((tripleCellData c).evaluateBasis (regularModule E) q f 0)+
           mulElem E 1 q (q+1) (by omega) c.z ((tripleCellData c).evaluateBasis (regularModule E) q f 1)),
        E.X.d q (q+1) ((tripleCellData c).evaluateBasis (regularModule E) q f 3)-
          (mulElem E 1 q (q+1) (by omega) c.b ((tripleCellData c).evaluateBasis (regularModule E) q f 0)+
           mulElem E 1 q (q+1) (by omega) c.a ((tripleCellData c).evaluateBasis (regularModule E) q f 1)+
           mulElem E 1 q (q+1) (by omega) c.z ((tripleCellData c).evaluateBasis (regularModule E) q f 2))] j := by
  rw [finiteHom_d_evaluate,tripleCellData_basis_d]
  fin_cases j <;> simp [Fin.sum_univ_four,tripleMatrix]

end
end MaoLuCY
