import DGAlgebra.Basic
import Mathlib.CategoryTheory.Monoidal.Mod_

/-!
# Left DG modules and restriction of scalars

A left DG module is a module object over an algebra object in the monoidal
category of cochain complexes. In particular, its action satisfies the
graded Leibniz rule through the Koszul tensor differential.
-/

universe u

open CategoryTheory MonoidalCategory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R]

/-- Left DG modules over a unital associative DG algebra. -/
abbrev LeftModule (A : Algebra R) := Mod_ (Complex.{u, u} R) A.X

/-- The underlying cochain complex of a left DG module. -/
abbrev forgetModule (A : Algebra R) : LeftModule A ⥤ Complex.{u, u} R :=
  Mod_.forget A.X

/-- Every DG algebra acts on itself by multiplication. -/
abbrev regularModule (A : Algebra R) : LeftModule A := Mod_.regular A.X

/-- Every cochain complex is a module over the base DG algebra. -/
def asBaseModule (K : Complex.{u, u} R) : LeftModule (baseAlgebra R) := by
  change Mod_ (Complex.{u, u} R) (𝟙_ (Complex.{u, u} R))
  exact ⟨K⟩

/-- Restriction of scalars along a genuine morphism of DG algebras. -/
abbrev restrictScalars {A B : Algebra R} (f : A ⟶ B) :
    LeftModule B ⥤ LeftModule A := Mod_.comap f.hom

/-- A DG module morphism is a quasi-isomorphism precisely when the induced
map of its underlying complexes is a quasi-isomorphism in mathlib. -/
abbrev IsQuasiIso {A : Algebra R} {M N : LeftModule A} (f : M ⟶ N) : Prop :=
  QuasiIso f.hom

/-- Restriction of scalars preserves and reflects quasi-isomorphisms. -/
theorem restrictScalars_quasiIso_iff {A B : Algebra R} (f : A ⟶ B)
    {M N : LeftModule B} (g : M ⟶ N) :
    IsQuasiIso ((restrictScalars f).map g) ↔ IsQuasiIso g := Iff.rfl

/-- Module quasi-isomorphisms compose. -/
theorem module_quasiIso_comp {A : Algebra R} {M N P : LeftModule A}
    (f : M ⟶ N) (g : N ⟶ P) [IsQuasiIso f] [IsQuasiIso g] :
    IsQuasiIso (f ≫ g) :=
  DGAlgebra.quasiIso_comp f.hom g.hom

/-- Homotopic underlying module maps are simultaneously quasi-isomorphisms.
The homotopy in this statement is a homotopy of underlying `R`-complexes. -/
theorem module_quasiIso_iff_of_homotopy {A : Algebra R} {M N : LeftModule A}
    {f g : M ⟶ N} (h : Homotopy f.hom g.hom) :
    IsQuasiIso f ↔ IsQuasiIso g :=
  DGAlgebra.quasiIso_iff_of_homotopy h

end DGAlgebra
