import DGAlgebra.Modules
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# The derived category of modules over an arbitrary DG algebra

We localize actual strict DG module morphisms at the quasi-isomorphisms
of their underlying complexes. This is a localization of DG modules,
not the derived category of a category obtained by adding another grading.
The construction has its full localization universal property.
-/

universe u v w

open CategoryTheory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

/-- The actual quasi-isomorphisms of strict DG modules. -/
def quasiIsomorphisms : MorphismProperty (LeftModule A) := fun _ _ f => IsQuasiIso f

/-- The derived category of DG A-modules, with no additional complex grading. -/
def Derived := (quasiIsomorphisms A).Localization

instance : Category (Derived A) := inferInstanceAs (Category ((quasiIsomorphisms A).Localization))

/-- Localization from strict DG modules to the derived category. -/
def toDerived : LeftModule A ⥤ Derived A := (quasiIsomorphisms A).Q

instance toDerived_isLocalization : (toDerived A).IsLocalization (quasiIsomorphisms A) :=
  inferInstanceAs ((quasiIsomorphisms A).Q.IsLocalization (quasiIsomorphisms A))

/-- Cohomology of a DG module, retaining its base-ring module structure. -/
def moduleCohomology (n : ℤ) : LeftModule A ⥤ ModuleCat R :=
  forgetModule A ⋙ HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n

theorem moduleCohomology_inverts (n : ℤ) :
    (quasiIsomorphisms A).IsInvertedBy (moduleCohomology A n) := by
  intro M N f hf
  letI : QuasiIso f.hom := hf
  change IsIso (homologyMap f.hom n)
  infer_instance

/-- The extended cohomology functor on the genuine DG module localization. -/
def derivedCohomology (n : ℤ) : Derived A ⥤ ModuleCat R :=
  Localization.lift (moduleCohomology A n) (moduleCohomology_inverts A n) (toDerived A)

/-- Cohomology on the localization agrees with ordinary module cohomology. -/
def derivedCohomologyFactors (n : ℤ) :
    toDerived A ⋙ derivedCohomology A n ≅ moduleCohomology A n :=
  Localization.fac (moduleCohomology A n) (moduleCohomology_inverts A n) (toDerived A)

/-- A strict DG module map is inverted exactly when it is a quasi-isomorphism. -/
theorem toDerived_map_isIso_iff {M N : LeftModule A} (f : M ⟶ N) :
    IsIso ((toDerived A).map f) ↔ IsQuasiIso f := by
  constructor
  · intro hf
    letI := hf
    change QuasiIso f.hom
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (NatIso.isIso_map_iff (derivedCohomologyFactors A n) f).1
      (inferInstanceAs (IsIso ((derivedCohomology A n).map ((toDerived A).map f))))
  · intro hf
    exact Localization.inverts (toDerived A) (quasiIsomorphisms A) f hf

variable {E : Type v} [Category.{w} E]

/-- Every functor inverting DG quasi-isomorphisms extends to the derived category. -/
def derivedLift (F : LeftModule A ⥤ E) (hF : (quasiIsomorphisms A).IsInvertedBy F) :
    Derived A ⥤ E := Localization.lift F hF (toDerived A)

def derivedLiftFactors (F : LeftModule A ⥤ E)
    (hF : (quasiIsomorphisms A).IsInvertedBy F) :
    toDerived A ⋙ derivedLift A F hF ≅ F := Localization.fac F hF (toDerived A)

/-- Natural transformations out of D(A) are determined before localization. -/
theorem derived_natTrans_ext {F G : Derived A ⥤ E} (α β : F ⟶ G)
    (h : ∀ M : LeftModule A, α.app ((toDerived A).obj M) = β.app ((toDerived A).obj M)) :
    α = β := Localization.natTrans_ext (toDerived A) (quasiIsomorphisms A) h

variable {A} {B : Algebra R}

/-- Restriction of scalars sends DG quasi-isomorphisms to maps inverted in D(A). -/
theorem restriction_inverts_toDerived (f : A ⟶ B) :
    (quasiIsomorphisms B).IsInvertedBy (restrictScalars f ⋙ toDerived A) := by
  intro M N g hg
  exact (toDerived_map_isIso_iff A ((restrictScalars f).map g)).2 hg

/-- Restriction of scalars on the derived categories of arbitrary DG algebras. -/
def derivedRestrictScalars (f : A ⟶ B) : Derived B ⥤ Derived A :=
  derivedLift B (restrictScalars f ⋙ toDerived A) (restriction_inverts_toDerived f)

def derivedRestrictScalarsFactors (f : A ⟶ B) :
    toDerived B ⋙ derivedRestrictScalars f ≅ restrictScalars f ⋙ toDerived A :=
  derivedLiftFactors B (restrictScalars f ⋙ toDerived A) (restriction_inverts_toDerived f)

theorem restriction_moduleCohomology (f : A ⟶ B) (n : ℤ) :
    restrictScalars f ⋙ moduleCohomology A n = moduleCohomology B n := rfl

end DGAlgebra
