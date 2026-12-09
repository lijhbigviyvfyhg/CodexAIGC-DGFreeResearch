import MaoLuDerivedTensor.FlatReplacementNaturality

namespace MaoLuDerivedTensor
open CategoryTheory DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def flatDerivedUnit : flatToDerived A ⋙ derivedToFlat A ≅ 𝟭 _ :=
  Localization.liftNatIso (toFlatDerived A) (flatQuasiIsomorphisms A)
    (toFlatDerived A ⋙ (flatToDerived A ⋙ derivedToFlat A)) (toFlatDerived A ⋙ 𝟭 _)
    (flatToDerived A ⋙ derivedToFlat A) (𝟭 _)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (flatToDerivedFactors A) (derivedToFlat A) ≪≫
      flatStrictApproximationIso A ≪≫ (Functor.rightUnitor _).symm)

def flatDerivedEquivalence : FlatDerivedBimodule A ≌ HomotopyDerived (MaoLuBimod.enveloping A A) :=
  CategoryTheory.Equivalence.mk (flatToDerived A) (derivedToFlat A) (flatDerivedUnit A).symm (derivedFlatCounit A)

def flatStrictDerivedEquivalence : FlatDerivedBimodule A ≌ Derived (MaoLuBimod.enveloping A A) :=
  (flatDerivedEquivalence A).trans (derivedEquivalence (MaoLuBimod.enveloping A A)).symm

def flatBimoduleDerivedEquivalence : FlatDerivedBimodule A ≌ MaoLuBimod.DerivedBimodule A A :=
  (flatStrictDerivedEquivalence A).trans (MaoLuBimod.derivedEnvelopingEquivalence A A).symm

end
end MaoLuDerivedTensor
