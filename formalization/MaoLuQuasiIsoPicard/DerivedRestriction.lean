import MaoLuQuasiIsoPicard.RestrictionEnveloping

namespace MaoLuQuasiIsoPicard
open CategoryTheory HomologicalComplex DGAlgebra
open MaoLuBimod
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem leftRestriction_inverts (f : A ⟶ B) (C : DGAlgebra.Algebra R) :
    (bimoduleQuasiIsomorphisms B C).IsInvertedBy
      (InternalBimodule.restrictLeft f ⋙ toDerivedBimodule A C) := by
  intro M N g hg
  exact (toDerivedBimodule_map_isIso_iff A C ((InternalBimodule.restrictLeft f).map g)).2 hg

def derivedLeftRestriction (f : A ⟶ B) (C : DGAlgebra.Algebra R) :
    DerivedBimodule B C ⥤ DerivedBimodule A C :=
  Localization.lift (InternalBimodule.restrictLeft f ⋙ toDerivedBimodule A C)
    (leftRestriction_inverts f C) (toDerivedBimodule B C)

def derivedLeftRestrictionFactors (f : A ⟶ B) (C : DGAlgebra.Algebra R) :
    toDerivedBimodule B C ⋙ derivedLeftRestriction f C ≅
      InternalBimodule.restrictLeft f ⋙ toDerivedBimodule A C :=
  Localization.fac _ (leftRestriction_inverts f C) (toDerivedBimodule B C)

def derivedLeftRestrictionEnvelopingIso (f : A ⟶ B) (C : DGAlgebra.Algebra R) :
    derivedLeftRestriction f C ⋙ (derivedEnvelopingEquivalence A C).functor ≅
      (derivedEnvelopingEquivalence B C).functor ⋙
        derivedRestrictScalars (MaoLuEnvelope.envelopingMap f (𝟙 C)) := by
  let Q := toDerivedBimodule B C
  let Rf := InternalBimodule.restrictLeft (D := C) f
  let F := derivedLeftRestriction f C
  let EA := (derivedEnvelopingEquivalence A C).functor
  let EB := (derivedEnvelopingEquivalence B C).functor
  let TA := toEnvelopingFunctor A C
  let TB := toEnvelopingFunctor B C
  let QA := toDerived (enveloping A C)
  let QB := toDerived (enveloping B C)
  let r := restrictScalars (MaoLuEnvelope.envelopingMap f (𝟙 C))
  let Df := derivedRestrictScalars (MaoLuEnvelope.envelopingMap f (𝟙 C))
  change F ⋙ EA ≅ EB ⋙ Df
  refine Localization.liftNatIso Q (bimoduleQuasiIsomorphisms B C)
    (Q ⋙ (F ⋙ EA)) (Q ⋙ (EB ⋙ Df)) (F ⋙ EA) (EB ⋙ Df) ?_
  exact (Functor.associator Q F EA).symm ≪≫
    Functor.isoWhiskerRight (derivedLeftRestrictionFactors f C) EA ≪≫
    Functor.associator Rf (toDerivedBimodule A C) EA ≪≫
    Functor.isoWhiskerLeft Rf (derivedEnvelopingEquivalenceFactors A C) ≪≫
    (Functor.associator Rf TA QA).symm ≪≫
    Functor.isoWhiskerRight (envelopingRestrictionNatIso f C) QA ≪≫
    Functor.associator TB r QA ≪≫
    Functor.isoWhiskerLeft TB (derivedRestrictScalarsFactors (MaoLuEnvelope.envelopingMap f (𝟙 C))).symm ≪≫
    (Functor.associator TB QB Df).symm ≪≫
    Functor.isoWhiskerRight (derivedEnvelopingEquivalenceFactors B C).symm Df ≪≫
    Functor.associator Q EB Df

variable {k : Type u} [Field k] {A' B' : DGAlgebra.Algebra k}

theorem derivedLeftRestriction_isEquivalence (f : A' ⟶ B') (hf : QuasiIso f.hom)
    (C : DGAlgebra.Algebra k) : (derivedLeftRestriction f C).IsEquivalence := by
  letI := MaoLuEnvelope.envelopingRestriction_isEquivalence f (𝟙 C) hf
    (inferInstanceAs (QuasiIso (𝟙 C.X)))
  letI : (derivedLeftRestriction f C ⋙ (derivedEnvelopingEquivalence A' C).functor).IsEquivalence :=
    Functor.isEquivalence_of_iso (derivedLeftRestrictionEnvelopingIso f C).symm
  exact Functor.isEquivalence_of_comp_right (derivedLeftRestriction f C)
    (derivedEnvelopingEquivalence A' C).functor

end
end MaoLuQuasiIsoPicard
