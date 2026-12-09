import MaoLuKoszulExact.ShiftCochainAddPrime

namespace MaoLuKoszulExact
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem nativeModuleShiftAdd'_inv_hom (M : LeftModule A) (a b c : ℤ) (h : a+b=c) :
    ((shiftFunctorAdd' (LeftModule A) a b c h).inv.app M).hom =
      (shiftFunctorAdd' (Complex.{u,u} R) a b c h).inv.app M.X := by
  have he : (forgetModule A).mapIso ((shiftFunctorAdd' (LeftModule A) a b c h).app M) =
      (shiftFunctorAdd' (Complex.{u,u} R) a b c h).app M.X :=
    Iso.ext (moduleShiftAdd'_hom_hom M a b c h)
  exact congrArg Iso.inv he

theorem nativeModuleShiftAdd_inv_hom (M : LeftModule A) (a b : ℤ) :
    ((shiftFunctorAdd (LeftModule A) a b).inv.app M).hom =
      (shiftFunctorAdd (Complex.{u,u} R) a b).inv.app M.X := by
  simpa only [shiftFunctorAdd'_eq_shiftFunctorAdd] using
    nativeModuleShiftAdd'_inv_hom M a b (a+b) rfl

end
end MaoLuKoszulExact
