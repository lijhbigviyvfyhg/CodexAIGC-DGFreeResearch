import MaoLuBimod.RightModuleEquivalence
import DGAlgebra.Derived
import Mathlib.CategoryTheory.Localization.Equivalence

namespace MaoLuBimod
open CategoryTheory HomologicalComplex MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
universe u v w
variable {R : Type u} [CommRing R]

def forgetRightAction (A B : DGAlgebra.Algebra R) : Bimod A B ⥤ DGAlgebra.LeftModule A where
  obj M := {
    X := M.X
    mod := {
      smul := M.actLeft
      one_smul' := M.one_actLeft
      mul_smul' := M.left_assoc } }
  map f := Mod_.Hom.mk' f.hom f.left_act_hom
  map_id _ := Mod_.hom_ext _ _ rfl
  map_comp _ _ := Mod_.hom_ext _ _ rfl

/-- Quasi-isomorphisms of genuine DG bimodules, using their ordinary cochain complexes. -/
def bimoduleQuasiIsomorphisms (A B : DGAlgebra.Algebra R) : MorphismProperty (Bimod A B) :=
  fun _ _ f => QuasiIso f.hom

/-- The localization of actual `(A,B)` DG bimodules; no additional complex grading. -/
def DerivedBimodule (A B : DGAlgebra.Algebra R) := (bimoduleQuasiIsomorphisms A B).Localization

instance (A B : DGAlgebra.Algebra R) : Category (DerivedBimodule A B) :=
  inferInstanceAs (Category ((bimoduleQuasiIsomorphisms A B).Localization))

def toDerivedBimodule (A B : DGAlgebra.Algebra R) : Bimod A B ⥤ DerivedBimodule A B :=
  (bimoduleQuasiIsomorphisms A B).Q

instance (A B : DGAlgebra.Algebra R) :
    (toDerivedBimodule A B).IsLocalization (bimoduleQuasiIsomorphisms A B) :=
  inferInstanceAs ((bimoduleQuasiIsomorphisms A B).Q.IsLocalization _)

def bimoduleCohomology (A B : DGAlgebra.Algebra R) (n : ℤ) : Bimod A B ⥤ ModuleCat R :=
  Bimod.forget A ⋙ homologyFunctor (ModuleCat R) (ComplexShape.up ℤ) n

theorem bimoduleCohomology_inverts (A B : DGAlgebra.Algebra R) (n : ℤ) :
    (bimoduleQuasiIsomorphisms A B).IsInvertedBy (bimoduleCohomology A B n) := by
  intro M N f hf
  letI : QuasiIso f.hom := hf
  change IsIso (homologyMap f.hom n)
  infer_instance

def derivedBimoduleCohomology (A B : DGAlgebra.Algebra R) (n : ℤ) :
    DerivedBimodule A B ⥤ ModuleCat R :=
  Localization.lift (bimoduleCohomology A B n) (bimoduleCohomology_inverts A B n) (toDerivedBimodule A B)

def derivedBimoduleCohomologyFactors (A B : DGAlgebra.Algebra R) (n : ℤ) :
    toDerivedBimodule A B ⋙ derivedBimoduleCohomology A B n ≅ bimoduleCohomology A B n :=
  Localization.fac _ (bimoduleCohomology_inverts A B n) (toDerivedBimodule A B)

theorem toDerivedBimodule_map_isIso_iff (A B : DGAlgebra.Algebra R)
    {M N : Bimod A B} (f : M ⟶ N) :
    IsIso ((toDerivedBimodule A B).map f) ↔ QuasiIso f.hom := by
  constructor
  · intro hf
    letI := hf
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (NatIso.isIso_map_iff (derivedBimoduleCohomologyFactors A B n) f).1
      (inferInstanceAs (IsIso ((derivedBimoduleCohomology A B n).map ((toDerivedBimodule A B).map f))))
  · intro hf
    exact Localization.inverts (toDerivedBimodule A B) (bimoduleQuasiIsomorphisms A B) f hf

theorem forgetRightAction_inverts (A B : DGAlgebra.Algebra R) :
    (bimoduleQuasiIsomorphisms A B).IsInvertedBy (forgetRightAction A B ⋙ DGAlgebra.toDerived A) := by
  intro M N f hf
  exact (DGAlgebra.toDerived_map_isIso_iff A ((forgetRightAction A B).map f)).2 hf

def derivedForgetRightAction (A B : DGAlgebra.Algebra R) :
    DerivedBimodule A B ⥤ DGAlgebra.Derived A :=
  Localization.lift _ (forgetRightAction_inverts A B) (toDerivedBimodule A B)

def derivedForgetRightActionFactors (A B : DGAlgebra.Algebra R) :
    toDerivedBimodule A B ⋙ derivedForgetRightAction A B ≅
      forgetRightAction A B ⋙ DGAlgebra.toDerived A :=
  Localization.fac _ (forgetRightAction_inverts A B) (toDerivedBimodule A B)

theorem rightAsLeft_inverts (A B : DGAlgebra.Algebra R) :
    (bimoduleQuasiIsomorphisms A B).IsInvertedBy
      (rightAsLeftFunctor A B ⋙ DGAlgebra.toDerived (opposite B)) := by
  intro M N f hf
  exact (DGAlgebra.toDerived_map_isIso_iff (opposite B) ((rightAsLeftFunctor A B).map f)).2 hf

def derivedRightAsLeft (A B : DGAlgebra.Algebra R) :
    DerivedBimodule A B ⥤ DGAlgebra.Derived (opposite B) :=
  Localization.lift _ (rightAsLeft_inverts A B) (toDerivedBimodule A B)

def derivedRightAsLeftFactors (A B : DGAlgebra.Algebra R) :
    toDerivedBimodule A B ⋙ derivedRightAsLeft A B ≅
      rightAsLeftFunctor A B ⋙ DGAlgebra.toDerived (opposite B) :=
  Localization.fac _ (rightAsLeft_inverts A B) (toDerivedBimodule A B)

abbrev DerivedRightModule (B : DGAlgebra.Algebra R) := DerivedBimodule (DGAlgebra.baseAlgebra R) B

instance rightAsLeft_isLocalization (B : DGAlgebra.Algebra R) :
    (rightAsLeftFunctor (DGAlgebra.baseAlgebra R) B ⋙ DGAlgebra.toDerived (opposite B)).IsLocalization
      (bimoduleQuasiIsomorphisms (DGAlgebra.baseAlgebra R) B) := by
  let E := rightModuleEquivalence B
  exact Functor.IsLocalization.of_equivalence_source (DGAlgebra.toDerived (opposite B))
    (DGAlgebra.quasiIsomorphisms (opposite B)) _ _ E.symm
    (fun _ _ f hf => (bimoduleQuasiIsomorphisms (DGAlgebra.baseAlgebra R) B).le_isoClosure _ hf)
    (rightAsLeft_inverts (DGAlgebra.baseAlgebra R) B)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _)

def derivedRightModuleEquivalence (B : DGAlgebra.Algebra R) :
    DerivedRightModule B ≌ DGAlgebra.Derived (opposite B) :=
  Localization.uniq (toDerivedBimodule (DGAlgebra.baseAlgebra R) B)
    (rightAsLeftFunctor (DGAlgebra.baseAlgebra R) B ⋙ DGAlgebra.toDerived (opposite B))
    (bimoduleQuasiIsomorphisms (DGAlgebra.baseAlgebra R) B)

def derivedRightModuleEquivalenceFactors (B : DGAlgebra.Algebra R) :
    toDerivedBimodule (DGAlgebra.baseAlgebra R) B ⋙ (derivedRightModuleEquivalence B).functor ≅
      rightAsLeftFunctor (DGAlgebra.baseAlgebra R) B ⋙ DGAlgebra.toDerived (opposite B) :=
  Localization.compUniqFunctor _ _ _

end
end MaoLuBimod
