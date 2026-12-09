import DGAlgebra.ModuleHomotopy
import DGAlgebra.Derived

/-! Localization of the actual A-linear homotopy category of DG modules. -/

universe u v w

open CategoryTheory HomologicalComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

/-- Cohomology descends through A-linear homotopy classes. -/
def homotopyModuleCohomology (n : ℤ) : ModuleHomotopyCategory A ⥤ ModuleCat R :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation A) (moduleCohomology A n)
    (fun _ _ _ _ h => ModuleHomotopic.homologyMap_eq h n)

/-- Quasi-isomorphisms in K(A), detected by the actual cohomology functors. -/
def homotopyQuasiIsomorphisms : MorphismProperty (ModuleHomotopyCategory A) :=
  fun _ _ f => ∀ n : ℤ, IsIso ((homotopyModuleCohomology A n).map f)

theorem toModuleHomotopy_mem_quasiIso_iff {M N : LeftModule A} (f : M ⟶ N) :
    homotopyQuasiIsomorphisms A ((toModuleHomotopy A).map f) ↔ IsQuasiIso f := by
  change (∀ n : ℤ, IsIso (homologyMap f.hom n)) ↔ QuasiIso f.hom
  simp only [quasiIso_iff, quasiIsoAt_iff_isIso_homologyMap]

/-- D(A), constructed exactly as the localization of K(A) in Definition 7.2.7. -/
def HomotopyDerived := (homotopyQuasiIsomorphisms A).Localization

instance : Category (HomotopyDerived A) :=
  inferInstanceAs (Category ((homotopyQuasiIsomorphisms A).Localization))

def homotopyToDerived : ModuleHomotopyCategory A ⥤ HomotopyDerived A :=
  (homotopyQuasiIsomorphisms A).Q

instance homotopyToDerived_isLocalization :
    (homotopyToDerived A).IsLocalization (homotopyQuasiIsomorphisms A) :=
  inferInstanceAs ((homotopyQuasiIsomorphisms A).Q.IsLocalization (homotopyQuasiIsomorphisms A))

/-- The book's functor Q-tilde from strict DG modules to D(A). -/
def strictToHomotopyDerived : LeftModule A ⥤ HomotopyDerived A :=
  toModuleHomotopy A ⋙ homotopyToDerived A

theorem homotopyCohomology_inverts (n : ℤ) :
    (homotopyQuasiIsomorphisms A).IsInvertedBy (homotopyModuleCohomology A n) :=
  fun _ _ _ h => h n

def homotopyDerivedCohomology (n : ℤ) : HomotopyDerived A ⥤ ModuleCat R :=
  Localization.lift (homotopyModuleCohomology A n) (homotopyCohomology_inverts A n)
    (homotopyToDerived A)

def homotopyDerivedCohomologyFactors (n : ℤ) :
    homotopyToDerived A ⋙ homotopyDerivedCohomology A n ≅ homotopyModuleCohomology A n :=
  Localization.fac (homotopyModuleCohomology A n) (homotopyCohomology_inverts A n)
    (homotopyToDerived A)

theorem homotopyToDerived_map_isIso_iff {M N : ModuleHomotopyCategory A} (f : M ⟶ N) :
    IsIso ((homotopyToDerived A).map f) ↔ homotopyQuasiIsomorphisms A f := by
  constructor
  · intro hf n
    letI := hf
    exact (NatIso.isIso_map_iff (homotopyDerivedCohomologyFactors A n) f).1
      (inferInstanceAs (IsIso ((homotopyDerivedCohomology A n).map
        ((homotopyToDerived A).map f))))
  · intro hf
    exact Localization.inverts (homotopyToDerived A) (homotopyQuasiIsomorphisms A) f hf

theorem strictToHomotopyDerived_map_isIso_iff {M N : LeftModule A} (f : M ⟶ N) :
    IsIso ((strictToHomotopyDerived A).map f) ↔ IsQuasiIso f :=
  (homotopyToDerived_map_isIso_iff A _).trans (toModuleHomotopy_mem_quasiIso_iff A f)

theorem strictToHomotopyDerived_map_eq {M N : LeftModule A} {f g : M ⟶ N}
    (h : ModuleHomotopic f g) :
    (strictToHomotopyDerived A).map f = (strictToHomotopyDerived A).map g :=
  congrArg (homotopyToDerived A).map ((toModuleHomotopy_map_eq_iff A f g).2 h)

variable {E : Type v} [Category.{w} E]

def homotopyDerivedLift (F : ModuleHomotopyCategory A ⥤ E)
    (hF : (homotopyQuasiIsomorphisms A).IsInvertedBy F) : HomotopyDerived A ⥤ E :=
  Localization.lift F hF (homotopyToDerived A)

def homotopyDerivedLiftFactors (F : ModuleHomotopyCategory A ⥤ E)
    (hF : (homotopyQuasiIsomorphisms A).IsInvertedBy F) :
    homotopyToDerived A ⋙ homotopyDerivedLift A F hF ≅ F :=
  Localization.fac F hF (homotopyToDerived A)

end DGAlgebra
