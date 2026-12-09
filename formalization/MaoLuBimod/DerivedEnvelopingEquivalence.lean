import MaoLuBimod.EnvelopingReconstruction
import MaoLuBimod.DerivedEnveloping

namespace MaoLuBimod
open CategoryTheory
noncomputable section
universe u v
variable {R : Type u} [CommRing R]

instance enveloping_isLocalization (A B : DGAlgebra.Algebra R) :
    (toEnvelopingFunctor A B ⋙ DGAlgebra.toDerived (enveloping A B)).IsLocalization
      (bimoduleQuasiIsomorphisms A B) := by
  let E := envelopingEquivalence A B
  exact Functor.IsLocalization.of_equivalence_source (DGAlgebra.toDerived (enveloping A B))
    (DGAlgebra.quasiIsomorphisms (enveloping A B)) _ _ E.symm
    (fun _ _ f hf => (bimoduleQuasiIsomorphisms A B).le_isoClosure _ hf)
    (toEnveloping_inverts A B)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _)

/-- The localization of actual DG bimodules is equivalent to D(A ⊗ Bᵒᵖ). -/
def derivedEnvelopingEquivalence (A B : DGAlgebra.Algebra R) :
    DerivedBimodule A B ≌ DGAlgebra.Derived (enveloping A B) :=
  Localization.uniq (toDerivedBimodule A B)
    (toEnvelopingFunctor A B ⋙ DGAlgebra.toDerived (enveloping A B)) (bimoduleQuasiIsomorphisms A B)

def derivedEnvelopingEquivalenceFactors (A B : DGAlgebra.Algebra R) :
    toDerivedBimodule A B ⋙ (derivedEnvelopingEquivalence A B).functor ≅
      toEnvelopingFunctor A B ⋙ DGAlgebra.toDerived (enveloping A B) :=
  Localization.compUniqFunctor _ _ _

instance derivedToEnveloping_isEquivalence (A B : DGAlgebra.Algebra R) :
    (derivedToEnveloping A B).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (Localization.isoUniqFunctor (toDerivedBimodule A B)
      (toEnvelopingFunctor A B ⋙ DGAlgebra.toDerived (enveloping A B)) (bimoduleQuasiIsomorphisms A B)
      (derivedToEnveloping A B) (derivedToEnvelopingFactors A B)).symm

/-- K-projectivity in the genuine enveloping-module model. -/
def IsBimoduleKProjective {A B : DGAlgebra.Algebra R} (M : Bimod A B) : Prop :=
  DGAlgebra.IsKProjective (toEnvelopingModule M)

def bimoduleResolutionSource {A B : DGAlgebra.Algebra R} (M : Bimod A B) : Bimod A B :=
  fromEnvelopingBimod (DGAlgebra.moduleKProjectiveResolution (toEnvelopingModule M)).source

def bimoduleResolutionMap {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    bimoduleResolutionSource M ⟶ M :=
  (fromEnvelopingFunctor A B).map (DGAlgebra.moduleKProjectiveResolution (toEnvelopingModule M)).map ≫
    (fromToIso M).hom

theorem bimoduleResolution_quasiIso {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    QuasiIso (bimoduleResolutionMap M).hom := by
  change QuasiIso ((DGAlgebra.moduleKProjectiveResolution (toEnvelopingModule M)).map.hom ≫ 𝟙 M.X)
  letI : QuasiIso (DGAlgebra.moduleKProjectiveResolution (toEnvelopingModule M)).map.hom :=
    (DGAlgebra.moduleKProjectiveResolution (toEnvelopingModule M)).quasiIso
  exact DGAlgebra.quasiIso_comp _ (𝟙 M.X)

theorem bimoduleResolution_projective {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    IsBimoduleKProjective (bimoduleResolutionSource M) := by
  let ρ := DGAlgebra.moduleKProjectiveResolution (toEnvelopingModule M)
  apply (DGAlgebra.isKProjective_iff _).2
  exact (DGAlgebra.homotopyKProjective (enveloping A B)).prop_of_iso
    ((DGAlgebra.toModuleHomotopy (enveloping A B)).mapIso (toFromIso ρ.source).symm)
    ((DGAlgebra.isKProjective_iff _).1 ρ.projective)

def bimoduleResolutionDerivedIso {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    (toDerivedBimodule A B).obj (bimoduleResolutionSource M) ≅ (toDerivedBimodule A B).obj M := by
  haveI := (toDerivedBimodule_map_isIso_iff A B (bimoduleResolutionMap M)).2 (bimoduleResolution_quasiIso M)
  exact asIso ((toDerivedBimodule A B).map (bimoduleResolutionMap M))

variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def bimoduleRHom (A B : DGAlgebra.Algebra R) :
    (DerivedBimodule A B)ᵒᵖ ⥤ DerivedBimodule A B ⥤ DerivedCategory (ModuleCat R) :=
  (derivedEnvelopingEquivalence A B).functor.op ⋙ DGAlgebra.RHom (enveloping A B) ⋙
    (Functor.whiskeringLeft (DerivedBimodule A B) (DGAlgebra.Derived (enveloping A B))
      (DerivedCategory (ModuleCat R))).obj (derivedEnvelopingEquivalence A B).functor

end
end MaoLuBimod
