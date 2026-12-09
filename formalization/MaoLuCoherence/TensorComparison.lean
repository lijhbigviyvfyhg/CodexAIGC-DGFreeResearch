import MaoLuCoherence.DerivedBicategory

namespace MaoLuCoherence
open CategoryTheory DGAlgebra
open MaoLuDerivedPairs
noncomputable section
universe u
variable {k : Type u} [Field k] (A B C : DGAlgebra.Algebra k)

theorem explicitFlatTensor_fac :
    flatPairLocalization A B C ⋙ explicitFlatTensor A B C=
      flatTensor A B C ⋙ toFlatDerived (A,C) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  rintro ⟨M,N⟩ ⟨M',N'⟩ ⟨f,g⟩
  simpa only [Functor.comp_map,Functor.prod_map,eqToHom_refl,Category.comp_id,Category.id_comp]
    using explicitFlatTensor_map A B C f g

def explicitFlatTensorFactors :
    flatPairLocalization A B C ⋙ explicitFlatTensor A B C ≅
      flatTensor A B C ⋙ toFlatDerived (A,C) := eqToIso (explicitFlatTensor_fac A B C)

instance explicitFlatTensor_lifting :
    Localization.Lifting (flatPairLocalization A B C)
      ((flatQuasiIsomorphisms (A,B)).prod (flatQuasiIsomorphisms (B,C)))
      (flatTensor A B C ⋙ toFlatDerived (A,C)) (explicitFlatTensor A B C) where
  iso' := explicitFlatTensorFactors A B C

def priorTensorComparison : explicitFlatTensor A B C ≅ derivedFlatTensor A B C := by
  letI := flatPair_isLocalization A B C
  letI : Localization.Lifting (flatPairLocalization A B C)
      ((flatQuasiIsomorphisms (A,B)).prod (flatQuasiIsomorphisms (B,C)))
      (flatTensor A B C ⋙ toFlatDerived (A,C)) (derivedFlatTensor A B C) :=
    ⟨derivedFlatTensorFactors A B C⟩
  exact Localization.liftNatIso (flatPairLocalization A B C)
    ((flatQuasiIsomorphisms (A,B)).prod (flatQuasiIsomorphisms (B,C)))
    (flatTensor A B C ⋙ toFlatDerived (A,C)) (flatTensor A B C ⋙ toFlatDerived (A,C))
    (explicitFlatTensor A B C) (derivedFlatTensor A B C) (Iso.refl _)

def coherentDerivedTensor : MaoLuBimod.DerivedBimodule A B × MaoLuBimod.DerivedBimodule B C ⥤
    MaoLuBimod.DerivedBimodule A C :=
  ((flatBimoduleDerivedEquivalence (A,B)).inverse.prod
    (flatBimoduleDerivedEquivalence (B,C)).inverse) ⋙ explicitFlatTensor A B C ⋙
      (flatBimoduleDerivedEquivalence (A,C)).functor

def actualTensorComparison : coherentDerivedTensor A B C ≅ derivedTensor A B C :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (priorTensorComparison A B C)
    (flatBimoduleDerivedEquivalence (A,C)).functor)

end
end MaoLuCoherence
