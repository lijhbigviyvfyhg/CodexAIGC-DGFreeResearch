import MaoLuKoszulExact.ShiftCochains

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulShift MaoLuKoszulFunctors
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

set_option maxHeartbeats 1200000 in
theorem moduleCochainLeftShift_add' {N P : LeftModule A} {q : ℤ}
    (z : aLinearCochains N P q) (a b c : ℤ) (h : a+b=c)
    (s t : ℤ) (hs : q+a=s) (ht : q+c=t) :
    moduleCochainLeftShift z c t ht =
      moduleCochainComp (strictMapToModuleCocycle
        ((shiftFunctorAdd' (LeftModule A) a b c h).hom.app N)).val
        (moduleCochainLeftShift (moduleCochainLeftShift z a s hs) b t (by omega))
        (zero_add t) := by
  subst c
  subst s
  subst t
  simpa only [shiftFunctorAdd'_eq_shiftFunctorAdd] using moduleCochainLeftShift_add z a b

theorem moduleShiftAdd'_hom_hom (N : LeftModule A) (a b c : ℤ) (h : a+b=c) :
    ((shiftFunctorAdd' (LeftModule A) a b c h).hom.app N).hom =
      (shiftFunctorAdd' (Complex.{u,u} R) a b c h).hom.app N.X := by
  subst c
  simp only [shiftFunctorAdd'_eq_shiftFunctorAdd]
  exact moduleShiftAddIso_hom_hom N a b

end
end MaoLuKoszulExact

