import MaoLuKoszulExact.ModuleHomTransport
import MaoLuKoszulFunctors.HomogeneousPrecomp

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem moduleHomTransport_precomp {N N' P : LeftModule A} (f : N ⟶ N')
    {a b : ℤ} (h : a=b) (z : aLinearCochains N' P a) :
    ((moduleHomComplex N P).XIsoOfEq h).hom
      (moduleCochainComp (strictMapToModuleCocycle f).val z (zero_add a)) =
      moduleCochainComp (strictMapToModuleCocycle f).val
        (((moduleHomComplex N' P).XIsoOfEq h).hom z) (zero_add b) := by
  subst b
  rfl

theorem moduleHomTransport_leftShift_input {N P : LeftModule A} {i j : ℤ}
    (h : i=j) (z : aLinearCochains N P i) (a m : ℤ) (hm : j+a=m) :
    moduleCochainLeftShift (((moduleHomComplex N P).XIsoOfEq h).hom z) a m hm =
      ((moduleHomComplex (shiftModule N a) P).XIsoOfEq (show i+a=m by omega)).hom
        (moduleCochainLeftShift z a (i+a) rfl) := by
  subst j
  subst m
  rfl

end
end MaoLuKoszulExact
