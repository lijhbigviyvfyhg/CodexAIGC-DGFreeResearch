import MaoLuFreeDiagonal.RhoBoundary

namespace MaoLuFreeDiagonal
open CategoryTheory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
open MaoLuDG MaoLuResolution MaoLuExt MaoLuCY
noncomputable section
variable {R : Type} [CommRing R]

def oddLinear (E : DGAlgebra.Algebra R) (x : E.X.X 1) (p q : ℤ) (h : p+1=q) :
    E.X.X p →ₗ[R] E.X.X q := ((regularRightOperator E 1 x).val.v p q h).hom

theorem tripleSource_first {E : DGAlgebra.Algebra R} (c : MaurerTriple E) (p q : ℤ) (h : p+1=q)
    (v : Fin 4 → E.X.X p) :
    (tripleCellData c).source.X.d p q v 0=E.X.d p q (v 0)+
      (oddLinear E c.z p q h (v 1)+oddLinear E c.a p q h (v 2)+oddLinear E c.b p q h (v 3)) := by
  obtain rfl : q=p+1 := h.symm
  exact tripleSource_d c p v 0

theorem nativeSignedBoundary_eq_oddLinear (D : DGData R) (p q : ℤ) (h : p+1=q)
    (v : Fin 3 → (enveloping (dgAlgebra D) (dgAlgebra D)).X.X p) :
    nativeSignedBoundary D p q h v=
      ∑ g : Fin 3, oddLinear (enveloping (dgAlgebra D) (dgAlgebra D))
        (oddDifference (dgAlgebra D) (paperGenerator D g)) p q h (v g) :=
  nativeSignedBoundary_eq_operators D p q h v

theorem diagonalCoefficients2_z (R : Type) [CommRing R] : (diagonalCoefficients2 R).z=
    oddDifference (dgAlgebra (data2 R)) (paperGenerator (data2 R) 2) := rfl
theorem diagonalCoefficients2_a (R : Type) [CommRing R] : (diagonalCoefficients2 R).a=
    oddDifference (dgAlgebra (data2 R)) (paperGenerator (data2 R) 0) := rfl
theorem diagonalCoefficients2_b (R : Type) [CommRing R] : (diagonalCoefficients2 R).b=
    oddDifference (dgAlgebra (data2 R)) (paperGenerator (data2 R) 1) := rfl

end
end MaoLuFreeDiagonal
