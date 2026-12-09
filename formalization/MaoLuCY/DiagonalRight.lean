import MaoLuCY.EnvelopingFlip
import MaoLuDual.InverseDual

namespace MaoLuCY
open CategoryTheory MonoidalCategory MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R]

/-- Convert any left enveloping module to the canonical right module via the signed switch. -/
def envelopingRightFunctor (A : DGAlgebra.Algebra R) :
    LeftModule (enveloping A A) ⥤ RightModule (enveloping A A) :=
  restrictScalars (envelopingFlip A).hom ⋙ leftAsRightFunctor (enveloping A A)

@[simp] theorem envelopingRightFunctor_map_hom (A : DGAlgebra.Algebra R)
    {M N : LeftModule (enveloping A A)} (f : M ⟶ N) :
    ((envelopingRightFunctor A).map f).hom=f.hom := rfl

/-- The actual diagonal as a right enveloping module, using the canonical switch. -/
def diagonalRight (A : DGAlgebra.Algebra R) : RightModule (enveloping A A) :=
  leftAsRight ((restrictScalars (envelopingFlip A).hom).obj (diagonal A))

@[simp] theorem diagonalRight_X (A : DGAlgebra.Algebra R) : (diagonalRight A).X=A.X := rfl

def diagonalRightDerived (A : DGAlgebra.Algebra R) : DerivedRightModule (enveloping A A) :=
  (toDerivedBimodule (baseAlgebra R) (enveloping A A)).obj (diagonalRight A)

end
end MaoLuCY
