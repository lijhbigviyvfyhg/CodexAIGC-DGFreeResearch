import DGAlgebra.ModuleDerivedHom
import DGAlgebra.ModuleHomHomotopyFunctor
import DGAlgebra.ModuleKResolutionComparison
import DGAlgebra.LocalizationFamily

/-! The projective construction of the derived Hom bifunctor, assuming enough resolutions. -/

universe u v

open CategoryTheory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def kProjectiveHomStrictFamily :
    (KProjectiveCategory A)ᵒᵖ ⥤ LeftModule A ⥤ DerivedCategory (ModuleCat R) :=
  ((homotopyKProjective A).ι.op ⋙ moduleHomHomotopyFunctor A) ⋙
    (Functor.whiskeringLeft (LeftModule A) (ModuleHomotopyCategory A)
      (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ))).obj (toModuleHomotopy A) ⋙
    (Functor.whiskeringRight (LeftModule A)
      (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) (DerivedCategory (ModuleCat R))).obj
        DerivedCategory.Qh

theorem kProjectiveHomStrictFamily_inverts (P : (KProjectiveCategory A)ᵒᵖ) :
    (quasiIsomorphisms A).IsInvertedBy ((kProjectiveHomStrictFamily A).obj P) := by
  intro M N f hf
  let p : LeftModule A := P.unop.obj.as
  have hp : IsKProjective p := (isKProjective_iff p).2 P.unop.property
  haveI := moduleHomPostcomp_quasiIso p hp f hf
  change IsIso (DerivedCategory.Qh.map
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      (moduleHomPostcomp p f)))
  apply (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso (ModuleCat R))
    (moduleHomPostcomp p f)).1
  change IsIso (DerivedCategory.Q.map (moduleHomPostcomp p f))
  infer_instance

def kProjectiveHomInvertingFamily :
    (KProjectiveCategory A)ᵒᵖ ⥤ (quasiIsomorphisms A).FunctorsInverting
      (DerivedCategory (ModuleCat R)) :=
  ObjectProperty.lift _ (kProjectiveHomStrictFamily A)
    (kProjectiveHomStrictFamily_inverts A)

def kProjectiveHomDerivedFamily :
    (KProjectiveCategory A)ᵒᵖ ⥤ Derived A ⥤ DerivedCategory (ModuleCat R) :=
  kProjectiveHomInvertingFamily A ⋙
    (Localization.functorEquivalence (toDerived A) (quasiIsomorphisms A)
      (DerivedCategory (ModuleCat R))).inverse

def kProjectiveHomDerivedFamilyFactors (P : (KProjectiveCategory A)ᵒᵖ) :
    toDerived A ⋙ (kProjectiveHomDerivedFamily A).obj P ≅
      (kProjectiveHomStrictFamily A).obj P :=
  Localization.fac _ (kProjectiveHomStrictFamily_inverts A P) (toDerived A)

def kProjectiveHomDerivedFamilyFactorsNat :
    kProjectiveHomDerivedFamily A ⋙
        (Functor.whiskeringLeft (LeftModule A) (Derived A)
          (DerivedCategory (ModuleCat R))).obj (toDerived A) ≅
      kProjectiveHomStrictFamily A :=
  localizationFamilyFactors (toDerived A) (quasiIsomorphisms A)
    (kProjectiveHomInvertingFamily A)

def kProjectiveStrictDerivedEquivalence (h : HasEnoughKProjectives A) :
    KProjectiveCategory A ≌ Derived A :=
  (kProjectiveDerivedEquivalence A h).trans (derivedEquivalence A).symm

def projectiveRHom (h : HasEnoughKProjectives A) :
    (Derived A)ᵒᵖ ⥤ Derived A ⥤ DerivedCategory (ModuleCat R) :=
  (kProjectiveStrictDerivedEquivalence A h).inverse.op ⋙ kProjectiveHomDerivedFamily A

def projectiveRHomFactors (h : HasEnoughKProjectives A) :
    (kProjectiveStrictDerivedEquivalence A h).functor.op ⋙ projectiveRHom A h ≅
      kProjectiveHomDerivedFamily A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (kProjectiveStrictDerivedEquivalence A h).op.unitIso.symm _ ≪≫
      Functor.leftUnitor _

end DGAlgebra
