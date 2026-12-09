import MaoLuEnvelope.EnvelopingMaps

namespace MaoLuEnvelope
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] {A A' B B' : DGAlgebra.Algebra k}

def derivedEnvelopingModel (f : A ⟶ A') (g : B ⟶ B')
    (hf : QuasiIso f.hom) (hg : QuasiIso g.hom) :
    Derived (MaoLuBimod.enveloping A' B') ≌ Derived (MaoLuBimod.enveloping A B) :=
  MaoLuScalar.quasiIsoStrictDerivedEquivalence (envelopingMap f g) (envelopingMap_quasiIso f g hf hg)

theorem envelopingRestriction_isEquivalence (f : A ⟶ A') (g : B ⟶ B')
    (hf : QuasiIso f.hom) (hg : QuasiIso g.hom) :
    (derivedRestrictScalars (envelopingMap f g)).IsEquivalence :=
  MaoLuScalar.derivedRestriction_isEquivalence _ (envelopingMap_quasiIso f g hf hg)

theorem envelopingRestriction_isTriangulated (f : A ⟶ A') (g : B ⟶ B') :
    (derivedRestrictScalars (envelopingMap f g)).IsTriangulated := inferInstance

theorem envelopingRestriction_linear (f : A ⟶ A') (g : B ⟶ B') :
    (derivedRestrictScalars (envelopingMap f g)).Linear k := inferInstance

def derivedBimoduleModel (f : A ⟶ A') (g : B ⟶ B')
    (hf : QuasiIso f.hom) (hg : QuasiIso g.hom) :
    MaoLuBimod.DerivedBimodule A' B' ≌ MaoLuBimod.DerivedBimodule A B :=
  (MaoLuBimod.derivedEnvelopingEquivalence A' B').trans
    ((derivedEnvelopingModel f g hf hg).trans (MaoLuBimod.derivedEnvelopingEquivalence A B).symm)

end
end MaoLuEnvelope
