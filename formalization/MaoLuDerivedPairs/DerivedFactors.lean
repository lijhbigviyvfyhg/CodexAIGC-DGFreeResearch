import MaoLuDerivedPairs.FlatDerivedEquivalence

namespace MaoLuDerivedPairs
open CategoryTheory MonoidalCategory DGAlgebra
noncomputable section
universe u
variable {k : Type u} [Field k] (p : DGAlgebra.Algebra k × DGAlgebra.Algebra k)

def flatBimoduleDerivedFactors : toFlatDerived p ⋙ (flatBimoduleDerivedEquivalence p).functor ≅
    (flatBimodProperty p).ι ⋙ MaoLuBimod.toDerivedBimodule p.1 p.2 := by
  let U := (flatBimodProperty p).ι
  let T := MaoLuBimod.toEnvelopingFunctor p.1 p.2
  let D := derivedEquivalence (MaoLuBimod.enveloping p.1 p.2)
  let E := MaoLuBimod.derivedEnvelopingEquivalence p.1 p.2
  let Q := toFlatDerived p
  let H := flatToDerived p
  change Q ⋙ ((H ⋙ D.inverse) ⋙ E.inverse) ≅ U ⋙ MaoLuBimod.toDerivedBimodule p.1 p.2
  exact (Functor.associator Q (H ⋙ D.inverse) E.inverse).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator Q H D.inverse).symm E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (flatToDerivedFactors p) D.inverse) E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.associator U (T ⋙ strictToHomotopyDerived (MaoLuBimod.enveloping p.1 p.2)) D.inverse)
      E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft U (Functor.associator T
      (strictToHomotopyDerived (MaoLuBimod.enveloping p.1 p.2)) D.inverse)) E.inverse ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft U (Functor.isoWhiskerLeft T
      (derivedEquivalenceInverseFactors (MaoLuBimod.enveloping p.1 p.2)))) E.inverse ≪≫
    Functor.associator U (T ⋙ toDerived (MaoLuBimod.enveloping p.1 p.2)) E.inverse ≪≫
    Functor.isoWhiskerLeft U (Localization.compUniqInverse (MaoLuBimod.toDerivedBimodule p.1 p.2)
      (T ⋙ toDerived (MaoLuBimod.enveloping p.1 p.2)) (MaoLuBimod.bimoduleQuasiIsomorphisms p.1 p.2))

end
end MaoLuDerivedPairs
