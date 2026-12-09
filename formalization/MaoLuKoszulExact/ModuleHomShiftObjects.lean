import MaoLuKoszulExact.NativeModuleShiftObjects
import DGAlgebra.ModuleHomotopy

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem nativeShift_HomComplex (N P : LeftModule A) (n : ℤ) :
    moduleHomComplex ((shiftFunctor (LeftModule A) n).obj N) P =
      moduleHomComplex (shiftModule N n) P :=
  congrArg (fun L : LeftModule A => moduleHomComplex L P) (nativeModuleShift_obj N n)

theorem nativeDoubleShift_HomComplex (N P : LeftModule A) (a b : ℤ) :
    moduleHomComplex ((shiftFunctor (LeftModule A) a ⋙ shiftFunctor (LeftModule A) b).obj N) P =
      moduleHomComplex (shiftModule (shiftModule N a) b) P :=
  congrArg (fun L : LeftModule A => moduleHomComplex L P) (nativeModuleDoubleShift_obj N a b)

end
end MaoLuKoszulExact
