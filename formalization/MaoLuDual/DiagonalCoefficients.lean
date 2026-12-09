import MaoLuDual.OddDifference
import MaoLuExt.Modules

namespace MaoLuDual
open CategoryTheory MonoidalCategory MaoLuBimod
noncomputable section
universe u
variable {R : Type u} [CommRing R]

/-- The first two actual degree-one coefficients of a triangular differential. -/
structure MaurerPair (E : DGAlgebra.Algebra R) where
  z : E.X.X 1
  a : E.X.X 1
  dz : E.X.d 1 2 z=0
  da : E.X.d 1 2 a=mulElem E 1 1 2 (by omega) z z

/-- The third coefficient includes both ordered products. -/
structure MaurerTriple (E : DGAlgebra.Algebra R) extends MaurerPair E where
  b : E.X.X 1
  db : E.X.d 1 2 b=mulElem E 1 1 2 (by omega) a z+mulElem E 1 1 2 (by omega) z a

def envelopingMaurerPair {A : DGAlgebra.Algebra R} (c : MaurerPair A) : MaurerPair (enveloping A A) where
  z := oddDifference A c.z
  a := oddDifference A c.a
  dz := by rw [oddDifference_d,c.dz,evenDifference_zero]
  da := by rw [oddDifference_d,c.da,oddDifference_square]

def envelopingMaurerTriple {A : DGAlgebra.Algebra R} (c : MaurerTriple A) : MaurerTriple (enveloping A A) where
  toMaurerPair := envelopingMaurerPair c.toMaurerPair
  b := oddDifference A c.b
  db := by
    change (enveloping A A).X.d 1 2 (oddDifference A c.b)=
      mulElem (enveloping A A) 1 1 2 (by omega) (oddDifference A c.a) (oddDifference A c.z)+
        mulElem (enveloping A A) 1 1 2 (by omega) (oddDifference A c.z) (oddDifference A c.a)
    rw [oddDifference_d,c.db,oddDifference_symmetric_product]

section Paper
variable {R : Type} [CommRing R]
open MaoLuDG MaoLuExt MaoLuResolution

def paperGenerator (D : DGData R) (i : Fin 3) : (dgAlgebra D).X.X 1 :=
  ⟨gen R i,(zDegree_nat 1 (gen R i)).2 (inDegree_gen i)⟩

theorem paper_mulElem_val (D : DGData R) (i j q : ℤ) (h : i+j=q)
    (a : (dgAlgebra D).X.X i) (b : (dgAlgebra D).X.X j) :
    (mulElem (dgAlgebra D) i j q h a b).val=a.val*b.val := by
  exact congrArg (fun f : (dgAlgebra D).X.X i ⊗ (dgAlgebra D).X.X j ⟶ (dgAlgebra D).X.X q =>
    (f (a ⊗ₜ[R] b)).val) (algebra_actionComponent D i j q h)

@[simp] theorem paperGenerator_d_val (D : DGData R) (i : Fin 3) :
    ((dgAlgebra D).X.d 1 2 (paperGenerator D i)).val=D.d (gen R i) :=
  algebraComplex_d D 1 (paperGenerator D i)

def paperMaurerPair1 (R : Type) [CommRing R] : MaurerPair (dgAlgebra (data1 R)) where
  z := paperGenerator (data1 R) 2
  a := paperGenerator (data1 R) 0
  dz := by apply Subtype.ext; exact d1_gen2
  da := by
    apply Subtype.ext
    rw [paperGenerator_d_val,paper_mulElem_val]
    exact d1_gen0

def paperMaurerTriple2 (R : Type) [CommRing R] : MaurerTriple (dgAlgebra (data2 R)) where
  z := paperGenerator (data2 R) 2
  a := paperGenerator (data2 R) 0
  b := paperGenerator (data2 R) 1
  dz := by apply Subtype.ext; exact d2_gen2
  da := by
    apply Subtype.ext
    rw [paperGenerator_d_val,paper_mulElem_val]
    exact d2_gen0
  db := by
    apply Subtype.ext
    rw [paperGenerator_d_val]
    change d2 R (gen R 1)=
      (mulElem (dgAlgebra (data2 R)) 1 1 2 (by omega)
        (paperGenerator (data2 R) 0) (paperGenerator (data2 R) 2)).val+
      (mulElem (dgAlgebra (data2 R)) 1 1 2 (by omega)
        (paperGenerator (data2 R) 2) (paperGenerator (data2 R) 0)).val
    rw [paper_mulElem_val,paper_mulElem_val]
    exact d2_gen1

def diagonalCoefficients1 (R : Type) [CommRing R] := envelopingMaurerPair (paperMaurerPair1 R)
def diagonalCoefficients2 (R : Type) [CommRing R] := envelopingMaurerTriple (paperMaurerTriple2 R)

end Paper
end
end MaoLuDual
