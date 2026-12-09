import DGAlgebra.Complexes
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.CategoryTheory.Monoidal.Mon_

/-!
# Differential graded algebras as algebra objects in cochain complexes

We use mathlib's tensor product of unbounded integer-indexed cochain complexes.
Its tensor differential has the Koszul sign `(-1)^i` on `A^i ⊗ d(B^j)`.
Consequently the multiplication being a chain map encodes the graded Leibniz
rule, rather than an unsigned replacement.

Two small instance bridges below connect the existing module tensor product
to the generic monoidal structure on cochain complexes in mathlib v4.22.0.
-/

universe u

open CategoryTheory MonoidalCategory

noncomputable section

namespace DGAlgebra

variable (R : Type u) [CommRing R]

/-- The tensor bifunctor is additive also in its outer argument. -/
instance curriedTensor_additive : (curriedTensor (ModuleCat.{u} R)).Additive where
  map_add := by intros; ext X; simp

/-- Tensoring on the right preserves the coproducts indexed by integers. -/
instance tensorRight_preservesColimits (X : ModuleCat.{u} R) :
    Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
  Limits.preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- A unital associative DG algebra over `R`, with cohomological grading.

Multiplication and unit are morphisms of actual cochain complexes, and the
associativity and unit laws are those of mathlib's `Mon_`.
-/
abbrev Algebra := Mon_ (Complex.{u, u} R)

/-- The base ring as a DG algebra concentrated in degree zero. -/
abbrev baseAlgebra : Algebra R := Mon_.trivial _

/-- Forget the algebra structure, retaining its underlying cochain complex. -/
abbrev forgetAlgebra : Algebra R ⥤ Complex.{u, u} R := Mon_.forget _

variable {R}

/-- Multiplication, as a morphism of cochain complexes. -/
abbrev multiplication (A : Algebra R) : A.X ⊗ A.X ⟶ A.X := Mon_Class.mul

/-- Compatibility of multiplication and differential, before expansion on
homogeneous tensor summands. The tensor differential includes Koszul signs. -/
theorem multiplication_comm_d (A : Algebra R) (i j : ℤ) :
    (A.X ⊗ A.X).d i j ≫ (multiplication A).f j =
      (multiplication A).f i ≫ A.X.d i j :=
  ((multiplication A).comm i j).symm

end DGAlgebra
