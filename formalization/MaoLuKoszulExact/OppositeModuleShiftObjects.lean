import MaoLuKoszulExact.NativeModuleShiftObjects
import Mathlib.CategoryTheory.Triangulated.Opposite.Basic

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem nativeOppositeModuleShift_obj (M : (LeftModule A)ᵒᵖ) (n : ℤ) :
    ((shiftFunctor (LeftModule A)ᵒᵖ n).obj M).unop = shiftModule M.unop (-n) := rfl

end
end MaoLuKoszulExact
