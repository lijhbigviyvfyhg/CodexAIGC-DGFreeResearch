import DGAlgebra.ModuleConeHomotopy
import DGAlgebra.ModuleShiftDerived
import Mathlib.CategoryTheory.Triangulated.Functor

/-! Standard cone triangles and their consecutive composites in K(A).
No distinguished-triangle axioms are asserted here. -/

universe u

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

def moduleStandardTriangle (f : M ⟶ N) : Triangle (LeftModule A) :=
  Triangle.mk f (moduleConeInr f) (moduleConeProj f)

def homotopyStandardTriangle (f : M ⟶ N) : Triangle (ModuleHomotopyCategory A) :=
  (toModuleHomotopy A).mapTriangle.obj (moduleStandardTriangle f)

def derivedStandardTriangle (f : M ⟶ N) : Triangle (HomotopyDerived A) :=
  (strictToHomotopyDerived A).mapTriangle.obj (moduleStandardTriangle f)

theorem homotopyStandardTriangle_comp₁₂ (f : M ⟶ N) :
    (homotopyStandardTriangle f).mor₁ ≫ (homotopyStandardTriangle f).mor₂ = 0 := by
  change (toModuleHomotopy A).map f ≫ (toModuleHomotopy A).map (moduleConeInr f) = 0
  rw [← Functor.map_comp,
    (toModuleHomotopy_map_eq_iff A _ _).2 (moduleCone_comp_inr_nullHomotopic f),
    Functor.map_zero]

theorem homotopyStandardTriangle_comp₂₃ (f : M ⟶ N) :
    (homotopyStandardTriangle f).mor₂ ≫ (homotopyStandardTriangle f).mor₃ = 0 := by
  change (toModuleHomotopy A).map (moduleConeInr f) ≫
    ((toModuleHomotopy A).map (moduleConeProj f) ≫
      ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app M) = 0
  rw [← Category.assoc, ← Functor.map_comp, moduleConeInr_comp_proj,
    Functor.map_zero]
  simp

theorem homotopyStandardTriangle_comp₃₁ (f : M ⟶ N) :
    (homotopyStandardTriangle f).mor₃ ≫
        (shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map
          (homotopyStandardTriangle f).mor₁ = 0 := by
  change ((toModuleHomotopy A).map (moduleConeProj f) ≫
    ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app M) ≫
      (shiftFunctor (ModuleHomotopyCategory A) (1 : ℤ)).map ((toModuleHomotopy A).map f) = 0
  rw [Category.assoc, ← Functor.commShiftIso_hom_naturality, ← Category.assoc,
    ← Functor.map_comp]
  change (toModuleHomotopy A).map (moduleConeProj f ≫ (moduleShiftFunctor (A := A) 1).map f) ≫
    ((toModuleHomotopy A).commShiftIso (1 : ℤ)).hom.app N = 0
  rw [(toModuleHomotopy_map_eq_iff A _ _).2 (moduleCone_proj_shift_nullHomotopic f),
    Functor.map_zero]
  simp

end DGAlgebra
