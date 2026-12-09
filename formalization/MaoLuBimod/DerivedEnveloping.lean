import MaoLuBimod.EnvelopingAction
import MaoLuBimod.DerivedBimodule
import DGAlgebra.ModuleRHomExists

namespace MaoLuBimod
open CategoryTheory HomologicalComplex
noncomputable section
universe u v
variable {R : Type u} [CommRing R]

theorem toEnveloping_quasiIso_iff (A B : DGAlgebra.Algebra R)
    {M N : Bimod A B} (f : M ⟶ N) :
    DGAlgebra.IsQuasiIso ((toEnvelopingFunctor A B).map f) ↔ QuasiIso f.hom := Iff.rfl

theorem toEnveloping_inverts (A B : DGAlgebra.Algebra R) :
    (bimoduleQuasiIsomorphisms A B).IsInvertedBy
      (toEnvelopingFunctor A B ⋙ DGAlgebra.toDerived (enveloping A B)) := by
  intro M N f hf
  exact (DGAlgebra.toDerived_map_isIso_iff (enveloping A B) ((toEnvelopingFunctor A B).map f)).2 hf

def derivedToEnveloping (A B : DGAlgebra.Algebra R) :
    DerivedBimodule A B ⥤ DGAlgebra.Derived (enveloping A B) :=
  Localization.lift _ (toEnveloping_inverts A B) (toDerivedBimodule A B)

def derivedToEnvelopingFactors (A B : DGAlgebra.Algebra R) :
    toDerivedBimodule A B ⋙ derivedToEnveloping A B ≅
      toEnvelopingFunctor A B ⋙ DGAlgebra.toDerived (enveloping A B) :=
  Localization.fac _ (toEnveloping_inverts A B) (toDerivedBimodule A B)

/-- The actual diagonal bimodule regarded as a module over the signed enveloping DG algebra. -/
def diagonal (A : DGAlgebra.Algebra R) : DGAlgebra.LeftModule (enveloping A A) :=
  toEnvelopingModule (Bimod.regular A)

def diagonalResolution (A : DGAlgebra.Algebra R) : DGAlgebra.KProjectiveResolution (diagonal A) :=
  DGAlgebra.moduleKProjectiveResolution (diagonal A)

theorem diagonalResolution_quasiIso (A : DGAlgebra.Algebra R) :
    DGAlgebra.IsQuasiIso (diagonalResolution A).map := (diagonalResolution A).quasiIso

theorem diagonalResolution_projective (A : DGAlgebra.Algebra R) :
    DGAlgebra.IsKProjective (diagonalResolution A).source := (diagonalResolution A).projective

/-- The diagonal is represented by its actual K-projective resolution in D(Aᵉ). -/
def diagonalResolutionIso (A : DGAlgebra.Algebra R) :
    (DGAlgebra.toDerived (enveloping A A)).obj (diagonalResolution A).source ≅
      (DGAlgebra.toDerived (enveloping A A)).obj (diagonal A) := by
  haveI := (DGAlgebra.toDerived_map_isIso_iff (enveloping A A) (diagonalResolution A).map).2
    (diagonalResolution_quasiIso A)
  exact asIso ((DGAlgebra.toDerived (enveloping A A)).map (diagonalResolution A).map)

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

/-- The base-ring valued derived Hom from the actual diagonal. A right Aᵉ-action is not asserted here. -/
def diagonalRHom (A : DGAlgebra.Algebra R) :
    DGAlgebra.Derived (enveloping A A) ⥤ DerivedCategory (ModuleCat R) :=
  (diagonalResolution A).derivedHom

/-- The underlying derived base complex of the inverse dualizing object. -/
def diagonalDualBase (A : DGAlgebra.Algebra R) : DerivedCategory (ModuleCat R) :=
  (diagonalRHom A).obj ((DGAlgebra.toDerived (enveloping A A)).obj
    (DGAlgebra.regularModule (enveloping A A)))

def diagonalRHomFactors (A : DGAlgebra.Algebra R) :
    DGAlgebra.toDerived (enveloping A A) ⋙ diagonalRHom A ≅
      DGAlgebra.moduleHomCovariant (diagonalResolution A).source ⋙ DerivedCategory.Q :=
  DGAlgebra.kProjectiveDerivedHomFactors _ (diagonalResolution A).projective

end
end MaoLuBimod
