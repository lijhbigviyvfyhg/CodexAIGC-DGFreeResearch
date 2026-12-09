import DGAlgebra.ModuleTriangleShiftStrict

/-! Standard DG-module triangles are preserved by integer shifts. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
open CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

set_option maxHeartbeats 1200000 in
def homotopyStandardTriangleShiftIso (f : M ⟶ N) (n : ℤ) :
    (Triangle.shiftFunctor (ModuleHomotopyCategory A) n).obj (homotopyStandardTriangle f) ≅
      homotopyStandardTriangle (moduleShiftStrictMap A f n) :=
  ((toModuleHomotopy A).mapTriangleCommShiftIso n).symm.app (moduleStandardTriangle f) ≪≫
    (toModuleHomotopy A).mapTriangle.mapIso (moduleStandardTriangleShiftIso f n)

theorem moduleDistinguished_shift {T : Triangle (ModuleHomotopyCategory A)}
    (hT : T ∈ moduleDistinguishedTriangles A) (n : ℤ) :
    (Triangle.shiftFunctor (ModuleHomotopyCategory A) n).obj T ∈
      moduleDistinguishedTriangles A := by
  obtain ⟨M, N, f, ⟨e⟩⟩ := hT
  exact ⟨shiftModule M n, shiftModule N n, moduleShiftStrictMap A f n,
    ⟨(Triangle.shiftFunctor _ n).mapIso e ≪≫ homotopyStandardTriangleShiftIso f n⟩⟩

end DGAlgebra


