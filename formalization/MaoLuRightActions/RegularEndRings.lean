import MaoLuRightActions.RankOneRingAction
import MaoLuRightActions.EndRingTransport
import MaoLuExactModels.RegularOrdinary
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance regularEndRingsDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

def moduleRegularEndEquiv (S : Type) [CommRing S] : S≃+*End (ModuleCat.of S S) :=
  (scalarEndEquiv S).trans (ModuleCat.endRingEquiv (R := S) (ModuleCat.of S S)).symm

def singleRegularEndEquiv (S : Type) [CommRing S] (p : ℤ) :
    S≃+*End ((DerivedCategory.Q (C := ModuleCat.{0} S)).obj
      ((single (ModuleCat S) (ComplexShape.up ℤ) p).obj (ModuleCat.of S S))) :=
  (moduleRegularEndEquiv S).trans (functorEndRingEquiv (DerivedCategory.singleFunctor (ModuleCat S) p) _)

def ordinaryRegularEndEquiv : S≃+*End ((ordinaryDerivedEquivalence (R := R) (S := S)).functor.obj
    ((toDerived (constantAlgebra S)).obj (regularModule (constantAlgebra S)))) :=
  (singleRegularEndEquiv S 0).trans (isoEndRingEquiv (regularDerivedOrdinaryIso (R := R) (S := S)).symm)

def DGRegularEndEquiv : S≃+*End ((toDerived (constantAlgebra (R := R) S)).obj (regularModule (constantAlgebra S))) :=
  (ordinaryRegularEndEquiv (R := R) (S := S)).trans
    (functorEndRingEquiv (ordinaryDerivedEquivalence (R := R) (S := S)).functor _).symm

end
end MaoLuRightActions
