import MaoLuMinimalization
import DGAlgebra.InternalModuleBimod

namespace MaoLuTiltingAction
open CategoryTheory DGAlgebra MaoLuBimod
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def baseBimoduleEquivalence (A : DGAlgebra.Algebra R) :
    LeftModule A ≌ Bimod A (baseAlgebra R) := InternalModule.bimodEquivalence A

theorem baseBimodule_forget_eq (A : DGAlgebra.Algebra R) :
    (baseBimoduleEquivalence A).inverse=forgetRightAction A (baseAlgebra R) := rfl

instance baseForget_isLocalization (A : DGAlgebra.Algebra R) :
    (forgetRightAction A (baseAlgebra R) ⋙ toDerived A).IsLocalization
      (bimoduleQuasiIsomorphisms A (baseAlgebra R)) := by
  let E := baseBimoduleEquivalence A
  exact Functor.IsLocalization.of_equivalence_source (toDerived A) (quasiIsomorphisms A)
    _ _ E (fun _ _ f hf => (bimoduleQuasiIsomorphisms A (baseAlgebra R)).le_isoClosure _ hf)
    (forgetRightAction_inverts A (baseAlgebra R))
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.unitIso.symm _ ≪≫ Functor.leftUnitor _)

def derivedBaseBimoduleEquivalence (A : DGAlgebra.Algebra R) :
    DerivedBimodule A (baseAlgebra R) ≌ Derived A :=
  Localization.uniq (toDerivedBimodule A (baseAlgebra R))
    (forgetRightAction A (baseAlgebra R) ⋙ toDerived A) (bimoduleQuasiIsomorphisms A (baseAlgebra R))

def derivedBaseBimoduleFactors (A : DGAlgebra.Algebra R) :
    toDerivedBimodule A (baseAlgebra R) ⋙ (derivedBaseBimoduleEquivalence A).functor ≅
      forgetRightAction A (baseAlgebra R) ⋙ toDerived A :=
  Localization.compUniqFunctor _ _ (bimoduleQuasiIsomorphisms A (baseAlgebra R))

variable {k : Type u} [Field k]

def flatModelModuleEquivalence (A : DGAlgebra.Algebra k) :
    MaoLuDerivedPairs.FlatDerivedBimodule (A,baseAlgebra k) ≌ Derived A :=
  (MaoLuDerivedPairs.flatBimoduleDerivedEquivalence (A,baseAlgebra k)).trans
    (derivedBaseBimoduleEquivalence A)

end
end MaoLuTiltingAction
