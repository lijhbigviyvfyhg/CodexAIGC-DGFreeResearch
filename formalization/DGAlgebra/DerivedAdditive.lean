import DGAlgebra.ModuleDerivedTriangulated
import Mathlib.CategoryTheory.Preadditive.Transfer

/-! Additive structure on the strict localization, transported along the derived equivalence. -/

universe u

open CategoryTheory Limits

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance derivedPreadditive : Preadditive (Derived A) :=
  Preadditive.ofFullyFaithful (derivedEquivalence A).fullyFaithfulFunctor

instance derivedEquivalenceFunctor_additive : (derivedEquivalence A).functor.Additive :=
  (derivedEquivalence A).fullyFaithfulFunctor.additive_ofFullyFaithful

instance derivedEquivalenceInverse_additive : (derivedEquivalence A).inverse.Additive :=
  (derivedEquivalence A).additive_inverse_of_FullyFaithful

instance derivedHasZeroObject : HasZeroObject (Derived A) :=
  (derivedEquivalence A).inverse.hasZeroObject_of_additive

instance derivedShift_additive (n : ℤ) : (shiftFunctor (Derived A) n).Additive := by
  letI : (shiftFunctor (Derived A) n ⋙ (derivedEquivalence A).functor).Additive :=
    Functor.additive_of_iso ((derivedEquivalence A).functor.commShiftIso n).symm
  exact Functor.additive_of_comp_faithful _ (derivedEquivalence A).functor

end DGAlgebra
