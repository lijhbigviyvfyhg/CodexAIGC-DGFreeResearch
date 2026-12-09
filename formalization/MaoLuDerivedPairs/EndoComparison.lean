import MaoLuDerivedPairs.DerivedTensor

namespace MaoLuDerivedPairs
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def endoFlatComparison : FlatDerivedBimodule (A,A) ≌ MaoLuDerivedTensor.FlatDerivedBimodule A := by
  letI := toFlatDerived_localization (A,A)
  letI : (MaoLuDerivedTensor.toFlatDerived A).IsLocalization (flatQuasiIsomorphisms (A,A)) :=
    MaoLuDerivedTensor.toFlatDerived_localization A
  exact Localization.uniq (toFlatDerived (A,A)) (MaoLuDerivedTensor.toFlatDerived A)
    (flatQuasiIsomorphisms (A,A))

def endoFlatComparisonFactors : toFlatDerived (A,A) ⋙ (endoFlatComparison A).functor ≅
    MaoLuDerivedTensor.toFlatDerived A := by
  letI := toFlatDerived_localization (A,A)
  letI : (MaoLuDerivedTensor.toFlatDerived A).IsLocalization (flatQuasiIsomorphisms (A,A)) :=
    MaoLuDerivedTensor.toFlatDerived_localization A
  exact Localization.compUniqFunctor (toFlatDerived (A,A)) (MaoLuDerivedTensor.toFlatDerived A)
    (flatQuasiIsomorphisms (A,A))

def endoActualComparison : (endoFlatComparison A).functor ⋙
      (MaoLuDerivedTensor.flatBimoduleDerivedEquivalence A).functor ≅
    (flatBimoduleDerivedEquivalence (A,A)).functor := by
  letI := toFlatDerived_localization (A,A)
  exact Localization.liftNatIso (toFlatDerived (A,A)) (flatQuasiIsomorphisms (A,A))
    (toFlatDerived (A,A) ⋙ ((endoFlatComparison A).functor ⋙
      (MaoLuDerivedTensor.flatBimoduleDerivedEquivalence A).functor))
    (toFlatDerived (A,A) ⋙ (flatBimoduleDerivedEquivalence (A,A)).functor)
    ((endoFlatComparison A).functor ⋙ (MaoLuDerivedTensor.flatBimoduleDerivedEquivalence A).functor)
    (flatBimoduleDerivedEquivalence (A,A)).functor
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (endoFlatComparisonFactors A)
        (MaoLuDerivedTensor.flatBimoduleDerivedEquivalence A).functor ≪≫
      MaoLuDerivedTensor.flatBimoduleDerivedFactors A ≪≫ (flatBimoduleDerivedFactors (A,A)).symm)

end
end MaoLuDerivedPairs
