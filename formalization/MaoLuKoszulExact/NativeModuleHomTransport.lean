import MaoLuKoszulExact.ModuleHomShiftObjects

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

set_option maxHeartbeats 1200000 in
theorem nativeDoubleShift_XIso_apply (N P : LeftModule A) (a b i j : ℤ) (h : i=j)
    (w : aLinearCochains (shiftModule (shiftModule N a) b) P i) :
    ((moduleHomComplex ((shiftFunctor (LeftModule A) a ⋙ shiftFunctor (LeftModule A) b).obj N) P).XIsoOfEq h).hom w =
      ((moduleHomComplex (shiftModule (shiftModule N a) b) P).XIsoOfEq h).hom w := by
  subst j
  rfl

end
end MaoLuKoszulExact

