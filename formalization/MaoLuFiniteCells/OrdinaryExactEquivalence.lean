import MaoLuFiniteCells.OrdinaryExactFunctor
import Mathlib.CategoryTheory.Triangulated.Adjunction

namespace MaoLuFiniteCells
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance ordinaryExactEquivalenceDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

instance exactOrdinaryFunctor_isEquivalence : (exactOrdinaryFunctor (R := R) (S := S)).IsEquivalence :=
  Functor.isEquivalence_of_iso (exactOrdinaryComparison (R := R) (S := S)).symm

/-- The whole ordinary comparison is an actual equivalence with the exact
signed shift structure, proved by the actual mapping-cone comparison. -/
def exactOrdinaryEquivalence : Derived (constantAlgebra (R := R) S)≌DerivedCategory (ModuleCat.{0} S) :=
  (exactOrdinaryFunctor (R := R) (S := S)).asEquivalence

instance exactOrdinaryEquivalence_functor_commShift :
    (exactOrdinaryEquivalence (R := R) (S := S)).functor.CommShift ℤ :=
  inferInstanceAs ((exactOrdinaryFunctor (R := R) (S := S)).CommShift ℤ)

instance exactOrdinaryEquivalence_functor_exact :
    (exactOrdinaryEquivalence (R := R) (S := S)).functor.IsTriangulated :=
  inferInstanceAs ((exactOrdinaryFunctor (R := R) (S := S)).IsTriangulated)

instance exactOrdinaryEquivalence_inverse_commShift :
    (exactOrdinaryEquivalence (R := R) (S := S)).inverse.CommShift ℤ :=
  exactOrdinaryEquivalence.commShiftInverse ℤ

instance exactOrdinaryEquivalence_shift : (exactOrdinaryEquivalence (R := R) (S := S)).CommShift ℤ :=
  exactOrdinaryEquivalence.commShift_of_functor ℤ

instance exactOrdinaryEquivalence_triangulated : (exactOrdinaryEquivalence (R := R) (S := S)).IsTriangulated :=
  Equivalence.IsTriangulated.mk' _ inferInstance

end
end MaoLuFiniteCells
