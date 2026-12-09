import MaoLuDerivedPairs.FlatReplacementNaturality

namespace MaoLuDerivedPairs
open CategoryTheory DGAlgebra
open MaoLuDerivedTensor
noncomputable section
universe u
variable {k : Type u} [Field k] (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k)

def flatDerivedUnit : flatToDerived p ⋙ derivedToFlat p ≅ 𝟭 _ :=
  Localization.liftNatIso (toFlatDerived p) (flatQuasiIsomorphisms p)
    (toFlatDerived p ⋙ (flatToDerived p ⋙ derivedToFlat p)) (toFlatDerived p ⋙ 𝟭 _)
    (flatToDerived p ⋙ derivedToFlat p) (𝟭 _)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (flatToDerivedFactors p) (derivedToFlat p) ≪≫
      flatStrictApproximationIso p ≪≫ (Functor.rightUnitor _).symm)

def flatDerivedEquivalence : FlatDerivedBimodule p ≌ HomotopyDerived (MaoLuBimod.enveloping p.1 p.2) :=
  CategoryTheory.Equivalence.mk (flatToDerived p) (derivedToFlat p) (flatDerivedUnit p).symm (derivedFlatCounit p)

def flatStrictDerivedEquivalence : FlatDerivedBimodule p ≌ Derived (MaoLuBimod.enveloping p.1 p.2) :=
  (flatDerivedEquivalence p).trans (derivedEquivalence (MaoLuBimod.enveloping p.1 p.2)).symm

def flatBimoduleDerivedEquivalence : FlatDerivedBimodule p ≌ MaoLuBimod.DerivedBimodule p.1 p.2 :=
  (flatStrictDerivedEquivalence p).trans (MaoLuBimod.derivedEnvelopingEquivalence p.1 p.2).symm

end
end MaoLuDerivedPairs
