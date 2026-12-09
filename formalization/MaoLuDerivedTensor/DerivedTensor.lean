import MaoLuDerivedTensor.FlatDerivedEquivalence

namespace MaoLuDerivedTensor
open CategoryTheory MonoidalCategory DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] (A : DGAlgebra.Algebra k)

def flatBimoduleDerivedFactors : toFlatDerived A ⋙ (flatBimoduleDerivedEquivalence A).functor ≅
    (flatBimodProperty A).ι ⋙ MaoLuBimod.toDerivedBimodule A A := by
  let U := (flatBimodProperty A).ι
  let T := MaoLuBimod.toEnvelopingFunctor A A
  let D := derivedEquivalence (MaoLuBimod.enveloping A A)
  let E := MaoLuBimod.derivedEnvelopingEquivalence A A
  let Q := toFlatDerived A
  let H := flatToDerived A
  change Q ⋙ ((H ⋙ D.inverse) ⋙ E.inverse) ≅ U ⋙ MaoLuBimod.toDerivedBimodule A A
  exact (Functor.associator Q (H ⋙ D.inverse) E.inverse).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator Q H D.inverse).symm E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (flatToDerivedFactors A) D.inverse) E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.associator U (T ⋙ strictToHomotopyDerived (MaoLuBimod.enveloping A A)) D.inverse)
      E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft U (Functor.associator T
      (strictToHomotopyDerived (MaoLuBimod.enveloping A A)) D.inverse)) E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft U (Functor.isoWhiskerLeft T
      (derivedEquivalenceInverseFactors (MaoLuBimod.enveloping A A)))) E.inverse ≪≫
    Functor.associator U (T ⋙ toDerived (MaoLuBimod.enveloping A A)) E.inverse ≪≫
    Functor.isoWhiskerLeft U (Localization.compUniqInverse (MaoLuBimod.toDerivedBimodule A A)
      (T ⋙ toDerived (MaoLuBimod.enveloping A A)) (MaoLuBimod.bimoduleQuasiIsomorphisms A A))

instance derivedBimoduleMonoidal : MonoidalCategory (MaoLuBimod.DerivedBimodule A A) :=
  Monoidal.transport (flatBimoduleDerivedEquivalence A)

instance flatDerivedBridge_monoidal : (flatBimoduleDerivedEquivalence A).functor.Monoidal :=
  inferInstanceAs ((Monoidal.equivalenceTransported (flatBimoduleDerivedEquivalence A)).functor.Monoidal)

def derivedTensorUnitIso : (𝟙_ (MaoLuBimod.DerivedBimodule A A)) ≅
    (MaoLuBimod.toDerivedBimodule A A).obj (Bimod.regular A) :=
  (flatBimoduleDerivedFactors A).app ⟨Bimod.regular A,regular_bimodule_kFlat A⟩

def derivedTensorFlatModelIso (M N : FlatBimodule A) :
    (MaoLuBimod.toDerivedBimodule A A).obj M.obj ⊗ (MaoLuBimod.toDerivedBimodule A A).obj N.obj ≅
      (MaoLuBimod.toDerivedBimodule A A).obj (M.obj.tensorBimod N.obj) :=
  tensorIso ((flatBimoduleDerivedFactors A).app M).symm ((flatBimoduleDerivedFactors A).app N).symm ≪≫
    Functor.Monoidal.μIso (toFlatDerived A ⋙ (flatBimoduleDerivedEquivalence A).functor) M N ≪≫
      (flatBimoduleDerivedFactors A).app (M ⊗ N)

def derivedTensorResolutionIso (M N : Bimod A A) :
    (MaoLuBimod.toDerivedBimodule A A).obj M ⊗ (MaoLuBimod.toDerivedBimodule A A).obj N ≅
      (MaoLuBimod.toDerivedBimodule A A).obj
        ((MaoLuBimod.bimoduleResolutionSource M).tensorBimod (MaoLuBimod.bimoduleResolutionSource N)) :=
  tensorIso (MaoLuBimod.bimoduleResolutionDerivedIso M).symm (MaoLuBimod.bimoduleResolutionDerivedIso N).symm ≪≫
    derivedTensorFlatModelIso A ⟨_,bimoduleResolution_kFlat M⟩ ⟨_,bimoduleResolution_kFlat N⟩

end
end MaoLuDerivedTensor
