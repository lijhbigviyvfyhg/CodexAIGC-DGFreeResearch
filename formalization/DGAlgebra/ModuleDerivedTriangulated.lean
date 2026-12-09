import DGAlgebra.ModuleAcyclic
import Mathlib.CategoryTheory.Localization.Triangulated

/-! The triangulated localization D(A) and its exact projection from K(A). -/

universe u

open CategoryTheory Limits
open CategoryTheory.Pretriangulated

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance homotopyQuasiIsomorphisms_multiplicative :
    (homotopyQuasiIsomorphisms A).IsMultiplicative := by
  rw [homotopyQuasiIsomorphisms_eq_acyclic_trW]
  infer_instance

instance homotopyQuasiIsomorphisms_leftFractions :
    (homotopyQuasiIsomorphisms A).HasLeftCalculusOfFractions := by
  rw [homotopyQuasiIsomorphisms_eq_acyclic_trW]
  infer_instance

instance homotopyQuasiIsomorphisms_rightFractions :
    (homotopyQuasiIsomorphisms A).HasRightCalculusOfFractions := by
  rw [homotopyQuasiIsomorphisms_eq_acyclic_trW]
  infer_instance

instance homotopyQuasiIsomorphisms_triangulation :
    (homotopyQuasiIsomorphisms A).IsCompatibleWithTriangulation := by
  rw [homotopyQuasiIsomorphisms_eq_acyclic_trW]
  infer_instance

instance homotopyDerivedPreadditive : Preadditive (HomotopyDerived A) :=
  inferInstanceAs (Preadditive ((homotopyQuasiIsomorphisms A).Localization))

instance homotopyDerivedHasZeroObject : HasZeroObject (HomotopyDerived A) :=
  inferInstanceAs (HasZeroObject ((homotopyQuasiIsomorphisms A).Localization))

instance homotopyToDerived_additive : (homotopyToDerived A).Additive :=
  inferInstanceAs ((homotopyQuasiIsomorphisms A).Q.Additive)

instance homotopyDerivedShift_additive (n : ℤ) :
    (shiftFunctor (HomotopyDerived A) n).Additive :=
  inferInstanceAs (shiftFunctor ((homotopyQuasiIsomorphisms A).Localization) n).Additive

instance homotopyDerivedPretriangulated : Pretriangulated (HomotopyDerived A) :=
  inferInstanceAs (Pretriangulated ((homotopyQuasiIsomorphisms A).Localization))

instance homotopyDerivedIsTriangulated : IsTriangulated (HomotopyDerived A) :=
  inferInstanceAs (IsTriangulated ((homotopyQuasiIsomorphisms A).Localization))

instance homotopyToDerived_isTriangulated : (homotopyToDerived A).IsTriangulated :=
  inferInstanceAs ((homotopyQuasiIsomorphisms A).Q.IsTriangulated)

theorem homotopyDerived_triangle_distinguished (T : Triangle (ModuleHomotopyCategory A))
    (hT : T ∈ moduleDistinguishedTriangles A) :
    (homotopyToDerived A).mapTriangle.obj T ∈ distTriang (HomotopyDerived A) :=
  (homotopyToDerived A).map_distinguished T hT

end DGAlgebra
