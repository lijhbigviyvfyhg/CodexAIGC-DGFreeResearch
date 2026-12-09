import MaoLuDGSupport.BaseModuleEquivalence
import DGAlgebra.DerivedComparison
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Localization.LocalizerMorphism

universe u v
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def baseModuleToNativeDerived : LeftModule (baseAlgebra R) ⥤ DerivedCategory (ModuleCat R) :=
  forgetModule (baseAlgebra R) ⋙ DerivedCategory.Q

instance baseModuleToNativeDerived_isLocalization :
    baseModuleToNativeDerived.IsLocalization (quasiIsomorphisms (baseAlgebra R)) := by
  let W := HomologicalComplex.quasiIso (ModuleCat R) (ComplexShape.up ℤ)
  have hW : W = (MorphismProperty.isomorphisms _).inverseImage
      (DerivedCategory.Q (C := ModuleCat R)) := by
    ext K L f
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) f).symm
  letI : W.RespectsIso := by rw [hW]; infer_instance
  let Φ : LocalizerMorphism (quasiIsomorphisms (baseAlgebra R)) W := {
    functor := forgetModule (baseAlgebra R)
    map := fun _ _ _ h => h }
  letI : Φ.functor.IsEquivalence := forgetBaseModule_isEquivalence
  have h : W ≤ (quasiIsomorphisms (baseAlgebra R)).map Φ.functor := by
    change W ≤ (W.inverseImage (forgetModule (baseAlgebra R))).map (forgetModule (baseAlgebra R))
    rw [W.map_inverseImage_eq_of_isEquivalence]
  letI : Φ.IsLocalizedEquivalence := LocalizerMorphism.IsLocalizedEquivalence.of_equivalence Φ h
  exact LocalizerMorphism.IsLocalizedEquivalence.isLocalization Φ (DerivedCategory.Q (C := ModuleCat R))

def baseDerivedEquivalence : HomotopyDerived (baseAlgebra R) ≌ DerivedCategory (ModuleCat R) :=
  Localization.uniq (strictToHomotopyDerived (baseAlgebra R))
    baseModuleToNativeDerived (quasiIsomorphisms (baseAlgebra R))

def baseDerivedEquivalenceStrictFactors :
    strictToHomotopyDerived (baseAlgebra R) ⋙ baseDerivedEquivalence.functor ≅ baseModuleToNativeDerived :=
  Localization.compUniqFunctor (strictToHomotopyDerived (baseAlgebra R))
    baseModuleToNativeDerived (quasiIsomorphisms (baseAlgebra R))

def baseDerivedEquivalenceHomotopyFactors :
    homotopyToDerived (baseAlgebra R) ⋙ baseDerivedEquivalence.functor ≅
      forgetModuleHomotopyFunctor (baseAlgebra R) ⋙ DerivedCategory.Qh :=
  NatIso.ofComponents
    (fun X => baseDerivedEquivalenceStrictFactors.app X.as ≪≫
      (DerivedCategory.quotientCompQhIso (ModuleCat R)).symm.app X.as.X)
    (by
      rintro ⟨M⟩ ⟨N⟩ f
      obtain ⟨f, rfl⟩ := (toModuleHomotopy (baseAlgebra R)).map_surjective f
      exact (baseDerivedEquivalenceStrictFactors ≪≫
        Functor.isoWhiskerLeft (forgetModule (baseAlgebra R))
          (DerivedCategory.quotientCompQhIso (ModuleCat R)).symm).hom.naturality f)

end DGAlgebra
