import DGAlgebra.ModuleShiftForget

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem nativeModuleShift_map_hom {N N' : LeftModule A} (f : N ⟶ N') (n : ℤ) :
    ((shiftFunctor (LeftModule A) n).map f).hom = f.hom⟦n⟧' :=
  moduleShiftFunctor_map_hom f n

theorem nativeModuleShift_map_f {N N' : LeftModule A} (f : N ⟶ N') (n q : ℤ) :
    (((shiftFunctor (LeftModule A) n).map f).hom).f q = f.hom.f (q+n) := by
  rw [nativeModuleShift_map_hom]
  rfl

end
end MaoLuKoszulExact
