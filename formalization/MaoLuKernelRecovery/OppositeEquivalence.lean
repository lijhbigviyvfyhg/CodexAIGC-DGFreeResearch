import MaoLuKernelRecovery.OppositeComparison
import MaoLuKernelRecovery.Support.ModuleRestrictionIsoEquivalence
import Mathlib.CategoryTheory.Localization.Equivalence

namespace MaoLuKernelRecovery
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def oppositeBimoduleEquivalence (A B : DGAlgebra.Algebra R) :
    Bimod A B ≌ Bimod (oppositeAlgebra B) (oppositeAlgebra A) :=
  (bimoduleEnvelopingEquivalence A B).trans
    ((restrictScalarsIsoEquivalence (bimoduleOppositeEnvelopingIso A B)).trans
      (bimoduleEnvelopingEquivalence (oppositeAlgebra B) (oppositeAlgebra A)).symm)

theorem oppositeBimoduleEquivalence_functor (A B : DGAlgebra.Algebra R) :
    (oppositeBimoduleEquivalence A B).functor = bimoduleOppositeFunctor A B := rfl

def oppositeStrictToDerived (A B : DGAlgebra.Algebra R) :
    Bimod A B ⥤ DerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A) :=
  (oppositeBimoduleEquivalence A B).functor ⋙
    toDerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A)

theorem oppositeStrictToDerived_inverts (A B : DGAlgebra.Algebra R) :
    (bimoduleQuasiIsomorphisms A B).IsInvertedBy (oppositeStrictToDerived A B) := by
  intro P Q f hf
  exact Localization.inverts (toDerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A))
    (bimoduleQuasiIsomorphisms (oppositeAlgebra B) (oppositeAlgebra A)) _ hf

def unoppositeStrictToDerived (A B : DGAlgebra.Algebra R) :
    Bimod (oppositeAlgebra B) (oppositeAlgebra A) ⥤ DerivedBimodule A B :=
  (oppositeBimoduleEquivalence A B).inverse ⋙ toDerivedBimodule A B

theorem unoppositeStrictToDerived_inverts (A B : DGAlgebra.Algebra R) :
    (bimoduleQuasiIsomorphisms (oppositeAlgebra B) (oppositeAlgebra A)).IsInvertedBy
      (unoppositeStrictToDerived A B) := by
  intro P Q f hf
  exact Localization.inverts (toDerivedBimodule A B) (bimoduleQuasiIsomorphisms A B) _ hf

def oppositeDerivedFunctor (A B : DGAlgebra.Algebra R) :
    DerivedBimodule A B ⥤ DerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A) :=
  Localization.lift (oppositeStrictToDerived A B) (oppositeStrictToDerived_inverts A B)
    (toDerivedBimodule A B)

def unoppositeDerivedFunctor (A B : DGAlgebra.Algebra R) :
    DerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A) ⥤ DerivedBimodule A B :=
  Localization.lift (unoppositeStrictToDerived A B) (unoppositeStrictToDerived_inverts A B)
    (toDerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A))

def oppositeDerivedFactors (A B : DGAlgebra.Algebra R) :
    toDerivedBimodule A B ⋙ oppositeDerivedFunctor A B ≅ oppositeStrictToDerived A B :=
  Localization.fac (oppositeStrictToDerived A B) (oppositeStrictToDerived_inverts A B)
    (toDerivedBimodule A B)

def unoppositeDerivedFactors (A B : DGAlgebra.Algebra R) :
    toDerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A) ⋙ unoppositeDerivedFunctor A B ≅
      unoppositeStrictToDerived A B :=
  Localization.fac (unoppositeStrictToDerived A B) (unoppositeStrictToDerived_inverts A B)
    (toDerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A))

def oppositeDerivedEquivalence (A B : DGAlgebra.Algebra R) :
    DerivedBimodule A B ≌ DerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A) := by
  letI : Localization.Lifting (toDerivedBimodule A B) (bimoduleQuasiIsomorphisms A B)
      (oppositeStrictToDerived A B) (oppositeDerivedFunctor A B) := ⟨oppositeDerivedFactors A B⟩
  letI : Localization.Lifting (toDerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A))
      (bimoduleQuasiIsomorphisms (oppositeAlgebra B) (oppositeAlgebra A))
      (unoppositeStrictToDerived A B) (unoppositeDerivedFunctor A B) := ⟨unoppositeDerivedFactors A B⟩
  exact Localization.equivalence (toDerivedBimodule A B) (bimoduleQuasiIsomorphisms A B)
    (toDerivedBimodule (oppositeAlgebra B) (oppositeAlgebra A))
    (bimoduleQuasiIsomorphisms (oppositeAlgebra B) (oppositeAlgebra A))
    (oppositeStrictToDerived A B) (oppositeDerivedFunctor A B)
    (unoppositeStrictToDerived A B) (unoppositeDerivedFunctor A B)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (oppositeBimoduleEquivalence A B).functor (unoppositeDerivedFactors A B) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (oppositeBimoduleEquivalence A B).unitIso.symm _ ≪≫
      Functor.leftUnitor _)
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (oppositeBimoduleEquivalence A B).inverse (oppositeDerivedFactors A B) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (oppositeBimoduleEquivalence A B).counitIso _ ≪≫
      Functor.leftUnitor _)

end
end MaoLuKernelRecovery
