import DGAlgebra.ModuleShiftStructure

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem nativeModuleShift_obj (N : LeftModule A) (n : ℤ) :
    (shiftFunctor (LeftModule A) n).obj N = shiftModule N n := rfl

theorem nativeModuleDoubleShift_obj (N : LeftModule A) (a b : ℤ) :
    (shiftFunctor (LeftModule A) a ⋙ shiftFunctor (LeftModule A) b).obj N =
      shiftModule (shiftModule N a) b := rfl

end
end MaoLuKoszulExact
