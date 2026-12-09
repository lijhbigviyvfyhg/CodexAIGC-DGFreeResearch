import MaoLuKoszulExact.ContravShiftIso

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra MaoLuBimod MaoLuKoszulShift MaoLuKoszulFunctors
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

set_option maxHeartbeats 1200000 in
theorem homContravShiftNatIso_inv_app (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    (homContravShiftNatIso M n).inv.app (Opposite.op N) =
      (cancelShiftPair (homOpContravariant M) (homNegativeSource M n) n
        (homNegativeShiftPair M n)).hom.app (Opposite.op N) := by
  simp [homContravShiftNatIso,shiftFunctorOpIso]

end
end MaoLuKoszulExact
