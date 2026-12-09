import DGAlgebra.ModuleShiftForget

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem moduleShiftZero_hom_hom (N : LeftModule A) :
    ((shiftFunctorZero (LeftModule A) ℤ).hom.app N).hom =
      (shiftFunctorZero (Complex.{u,u} R) ℤ).hom.app N.X :=
  moduleShiftZeroIso_hom_hom N

theorem moduleShiftZero_hom_f (N : LeftModule A) (q : ℤ) :
    (((shiftFunctorZero (LeftModule A) ℤ).hom.app N).hom).f q =
      (N.X.XIsoOfEq (add_zero q)).hom := by
  rw [moduleShiftZero_hom_hom,CochainComplex.shiftFunctorZero_hom_app_f]

end
end MaoLuKoszulExact
