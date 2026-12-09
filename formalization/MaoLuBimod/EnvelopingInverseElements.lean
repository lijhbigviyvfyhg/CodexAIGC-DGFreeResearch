import MaoLuBimod.EnvelopingProducts

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def leftRestriction {A B : DGAlgebra.Algebra R} (M : DGAlgebra.LeftModule (enveloping A B)) :=
  (DGAlgebra.restrictScalars (envelopingLeftMap A B)).obj M

def rightRestrictionOp {A B : DGAlgebra.Algebra R} (M : DGAlgebra.LeftModule (enveloping A B)) :=
  (DGAlgebra.restrictScalars (envelopingRightMap A B)).obj M

@[simp] theorem leftRestriction_X {A B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (enveloping A B)) : (leftRestriction M).X=M.X := rfl

@[simp] theorem rightRestrictionOp_X {A B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (enveloping A B)) : (rightRestrictionOp M).X=M.X := rfl

theorem restrictElem {A D : DGAlgebra.Algebra R} (f : A ⟶ D) (M : DGAlgebra.LeftModule D)
    (i j q : ℤ) (h : i+j=q) (a : A.X.X i) (m : M.X.X j) :
    leftElem (DGAlgebra.InternalModule.toBimodObj A ((DGAlgebra.restrictScalars f).obj M))
      i j q h a m=
    leftElem (DGAlgebra.InternalModule.toBimodObj D M) i j q h (f.hom.f i a) m := by
  change (DGAlgebra.actionMap M).f q ((f.hom ▷ M.X).f q (tmul A.X M.X i j q h a m))=_
  rw [tmul_whiskerRight]
  rfl

theorem restricted_commute {A B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (enveloping A B))
    (i j k p s q : ℤ) (hp : j+k=p) (hs : i+k=s) (h : i+j+k=q)
    (b : B.X.X i) (a : A.X.X j) (m : M.X.X k) :
    leftElem (DGAlgebra.InternalModule.toBimodObj (opposite B) (rightRestrictionOp M))
      i p q (by omega) b
        (leftElem (DGAlgebra.InternalModule.toBimodObj A (leftRestriction M)) j k p hp a m)=
      (i*j).negOnePow • leftElem (DGAlgebra.InternalModule.toBimodObj A (leftRestriction M))
        j s q (by omega) a
          (leftElem (DGAlgebra.InternalModule.toBimodObj (opposite B) (rightRestrictionOp M)) i k s hs b m) := by
  simp only [leftRestriction,rightRestrictionOp,restrictElem]
  let L := DGAlgebra.InternalModule.toBimodObj (enveloping A B) M
  rw [← leftElem_assoc' L i j k (i+j) p q rfl hp h
    ((envelopingRightMap A B).hom.f i b) ((envelopingLeftMap A B).hom.f j a) m]
  rw [envelopingRightLeft_tmul,leftElem_units_left]
  congr 1
  rw [← leftElem_assoc' L j i k (i+j) s q (by omega) hs (by omega)
    ((envelopingLeftMap A B).hom.f j a) ((envelopingRightMap A B).hom.f i b) m]
  rw [envelopingLeftRight_tmul]

end
end MaoLuBimod
