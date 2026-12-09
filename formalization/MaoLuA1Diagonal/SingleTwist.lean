import MaoLuA1Diagonal.RawTwist

namespace MaoLuA1Diagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuFreeDiagonal
open CochainComplex.HomComplex
noncomputable section
variable {R : Type} [CommRing R]

theorem singleTwist_MC (E : DGAlgebra.Algebra R) (b : E.X.X 1)
    (hb : E.X.d 1 2 b=mulElem E 1 1 2 (by omega) b b) :
    δ 1 2 (regularRightOperator E 1 b).val+
      (regularRightOperator E 1 b).val.comp (n₁₂:=2) (regularRightOperator E 1 b).val (by omega)=0 := by
  rw [regularRightOperator_δ,hb,regularRightOperator_odd_comp]
  exact add_neg_cancel _

def singleTwist (E : DGAlgebra.Algebra R) (b : E.X.X 1)
    (hb : E.X.d 1 2 b=mulElem E 1 1 2 (by omega) b b) : LeftModule E :=
  twistModule (regularModule E) (regularRightOperator E 1 b) (singleTwist_MC E b hb)

theorem singleTwist_d (E : DGAlgebra.Algebra R) (b : E.X.X 1)
    (hb : E.X.d 1 2 b=mulElem E 1 1 2 (by omega) b b)
    (p q : ℤ) (h : p+1=q) (x : E.X.X p) :
    (singleTwist E b hb).X.d p q x=E.X.d p q x+oddLinear E b p q h x := by
  change (twistComplex (regularModule E) (regularRightOperator E 1 b) (singleTwist_MC E b hb)).d p q x=_
  rw [twistComplex_d _ _ _ p q h]
  rfl

abbrev A1 (R : Type) [CommRing R] := dgAlgebra (data1 R)
abbrev E1 (R : Type) [CommRing R] := enveloping (A1 R) (A1 R)
abbrev P1 (R : Type) [CommRing R] := diagonalCandidate1 R
def bDifference (R : Type) [CommRing R] : (E1 R).X.X 1 :=
  oddDifference (A1 R) (paperGenerator (data1 R) 1)

theorem paper_b_square (R : Type) [CommRing R] :
    (A1 R).X.d 1 2 (paperGenerator (data1 R) 1)=
      mulElem (A1 R) 1 1 2 (by omega) (paperGenerator (data1 R) 1) (paperGenerator (data1 R) 1) := by
  apply Subtype.ext
  rw [paperGenerator_d_val,MaoLuDual.paper_mulElem_val]
  exact d1_gen1

theorem bDifference_square (R : Type) [CommRing R] :
    (E1 R).X.d 1 2 (bDifference R)=mulElem (E1 R) 1 1 2 (by omega) (bDifference R) (bDifference R) := by
  change (E1 R).X.d 1 2 (oddDifference (A1 R) _)=_
  rw [oddDifference_d,paper_b_square]
  exact (oddDifference_square (A1 R) _).symm

def Q1 (R : Type) [CommRing R] : LeftModule (E1 R) :=
  singleTwist (E1 R) (bDifference R) (bDifference_square R)

end
end MaoLuA1Diagonal
