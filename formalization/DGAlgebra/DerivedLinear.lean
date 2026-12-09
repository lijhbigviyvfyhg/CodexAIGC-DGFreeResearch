import DGAlgebra.DerivedTriangulated
import Mathlib.CategoryTheory.Localization.Linear

/-! Base-ring linearity of both derived models, their shifts, and comparison functors. -/

universe u

open CategoryTheory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance homotopyDerivedLinear : Linear R (HomotopyDerived A) :=
  inferInstanceAs (Linear R ((homotopyQuasiIsomorphisms A).Localization))

instance homotopyToDerived_linear : (homotopyToDerived A).Linear R :=
  inferInstanceAs ((homotopyQuasiIsomorphisms A).Q.Linear R)

instance strictToHomotopyDerived_linear : (strictToHomotopyDerived A).Linear R :=
  inferInstanceAs ((toModuleHomotopy A ⋙ homotopyToDerived A).Linear R)

instance derivedLinear : Linear R (Derived A) :=
  Localization.linear R (toDerived A) (quasiIsomorphisms A)

instance toDerived_linear : (toDerived A).Linear R :=
  Localization.functor_linear R (toDerived A) (quasiIsomorphisms A)

instance derivedEquivalenceFunctor_linear : (derivedEquivalence A).functor.Linear R := by
  letI : Localization.Lifting (toDerived A) (quasiIsomorphisms A)
      (strictToHomotopyDerived A) (derivedEquivalence A).functor :=
    ⟨derivedEquivalenceFunctorFactors A⟩
  exact (Localization.functor_linear_iff (toDerived A) (quasiIsomorphisms A) R
    (strictToHomotopyDerived A) (derivedEquivalence A).functor).1 inferInstance

instance derivedEquivalenceInverse_linear : (derivedEquivalence A).inverse.Linear R := by
  letI : Localization.Lifting (strictToHomotopyDerived A) (quasiIsomorphisms A)
      (toDerived A) (derivedEquivalence A).inverse := ⟨derivedEquivalenceInverseFactors A⟩
  exact (Localization.functor_linear_iff (strictToHomotopyDerived A) (quasiIsomorphisms A) R
    (toDerived A) (derivedEquivalence A).inverse).1 inferInstance

instance homotopyDerivedShift_linear (n : ℤ) :
    (shiftFunctor (HomotopyDerived A) n).Linear R := by
  letI : Localization.Lifting (homotopyToDerived A) (homotopyQuasiIsomorphisms A)
      (shiftFunctor (ModuleHomotopyCategory A) n ⋙ homotopyToDerived A)
      (shiftFunctor (HomotopyDerived A) n) :=
    ⟨((homotopyToDerived A).commShiftIso n).symm⟩
  exact (Localization.functor_linear_iff (homotopyToDerived A) (homotopyQuasiIsomorphisms A) R
    (shiftFunctor (ModuleHomotopyCategory A) n ⋙ homotopyToDerived A)
    (shiftFunctor (HomotopyDerived A) n)).1 inferInstance

instance derivedShift_linear (n : ℤ) : (shiftFunctor (Derived A) n).Linear R := by
  letI : Localization.Lifting (toDerived A) (quasiIsomorphisms A)
      (shiftFunctor (LeftModule A) n ⋙ toDerived A) (shiftFunctor (Derived A) n) :=
    ⟨((toDerived A).commShiftIso n).symm⟩
  exact (Localization.functor_linear_iff (toDerived A) (quasiIsomorphisms A) R
    (shiftFunctor (LeftModule A) n ⋙ toDerived A) (shiftFunctor (Derived A) n)).1 inferInstance

end DGAlgebra
