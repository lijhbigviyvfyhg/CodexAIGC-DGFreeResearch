import DGAlgebra.ModuleHomQuasiIso
import DGAlgebra.DerivedLinear
import Mathlib.CategoryTheory.Localization.Opposite

/-! Derived Hom functors for a fixed K-projective source or K-injective target. -/

universe u v

open CategoryTheory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

theorem moduleHomCovariant_inverts (P : LeftModule A) (hP : IsKProjective P) :
    (quasiIsomorphisms A).IsInvertedBy
      (moduleHomCovariant P ⋙ DerivedCategory.Q (C := ModuleCat R)) := by
  intro M N f hf
  haveI := moduleHomPostcomp_quasiIso P hP f hf
  change IsIso (DerivedCategory.Q.map (moduleHomPostcomp P f))
  infer_instance

def kProjectiveDerivedHom (P : LeftModule A) (hP : IsKProjective P) :
    Derived A ⥤ DerivedCategory (ModuleCat R) :=
  derivedLift A (moduleHomCovariant P ⋙ DerivedCategory.Q)
    (moduleHomCovariant_inverts P hP)

def kProjectiveDerivedHomFactors (P : LeftModule A) (hP : IsKProjective P) :
    toDerived A ⋙ kProjectiveDerivedHom P hP ≅
      moduleHomCovariant P ⋙ DerivedCategory.Q :=
  derivedLiftFactors A _ (moduleHomCovariant_inverts P hP)

def moduleHomContravariant (I : LeftModule A) : (LeftModule A)ᵒᵖ ⥤ Complex R :=
  (moduleHomFunctor A).flip.obj I

theorem moduleHomContravariant_inverts (I : LeftModule A) (hI : IsKInjective I) :
    (quasiIsomorphisms A).op.IsInvertedBy
      (moduleHomContravariant I ⋙ DerivedCategory.Q (C := ModuleCat R)) := by
  intro M N f hf
  haveI := moduleHomPrecomp_quasiIso f.unop hf I hI
  change IsIso (DerivedCategory.Q.map (moduleHomPrecomp f.unop I))
  infer_instance

def kInjectiveDerivedHom (I : LeftModule A) (hI : IsKInjective I) :
    (Derived A)ᵒᵖ ⥤ DerivedCategory (ModuleCat R) :=
  Localization.lift (moduleHomContravariant I ⋙ DerivedCategory.Q)
    (moduleHomContravariant_inverts I hI) (toDerived A).op

def kInjectiveDerivedHomFactors (I : LeftModule A) (hI : IsKInjective I) :
    (toDerived A).op ⋙ kInjectiveDerivedHom I hI ≅
      moduleHomContravariant I ⋙ DerivedCategory.Q :=
  Localization.fac _ (moduleHomContravariant_inverts I hI) (toDerived A).op

def KProjectiveResolution.derivedHom {M : LeftModule A} (ρ : KProjectiveResolution M) :
    Derived A ⥤ DerivedCategory (ModuleCat R) :=
  kProjectiveDerivedHom ρ.source ρ.projective

def KInjectiveResolution.derivedHom {N : LeftModule A} (ρ : KInjectiveResolution N) :
    (Derived A)ᵒᵖ ⥤ DerivedCategory (ModuleCat R) :=
  kInjectiveDerivedHom ρ.target ρ.injective

end DGAlgebra
