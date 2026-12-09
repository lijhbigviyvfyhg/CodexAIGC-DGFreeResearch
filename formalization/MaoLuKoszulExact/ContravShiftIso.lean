import MaoLuKoszulExact.ShiftCochains
import MaoLuKoszulExact.ShiftPairCancel
import MaoLuKoszulShift.SourceShiftIso
import Mathlib.CategoryTheory.Triangulated.Opposite.Basic

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra MaoLuBimod MaoLuKoszulShift MaoLuKoszulFunctors
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def homNegativeSource (M : Bimod A B) (n : ℤ) :=
  (moduleShiftFunctor (A := A) (-n)).op ⋙ homOpContravariant M

set_option maxHeartbeats 1200000 in
def homNegativeShiftPair (M : Bimod A B) (n : ℤ) :
    homOpContravariant M ≅ homNegativeSource M n ⋙ shiftFunctor (LeftModule (opposite B)) (-n) :=
  signedHomShiftNatIso M (-n)

set_option maxHeartbeats 1200000 in
/-- The actual natural shift comparison uses the negative-opposite convention. -/
def homContravShiftNatIso (M : Bimod A B) (n : ℤ) :
    shiftFunctor (LeftModule A)ᵒᵖ n ⋙ homOpContravariant M ≅
      homOpContravariant M ⋙ shiftFunctor (LeftModule (opposite B)) n :=
  Functor.isoWhiskerRight (shiftFunctorOpIso (LeftModule A) n (-n) (add_neg_cancel n)) _ ≪≫
    (cancelShiftPair (homOpContravariant M) (homNegativeSource M n) n (homNegativeShiftPair M n)).symm

end
end MaoLuKoszulExact
