import DGAlgebra.ModuleRHomProjective

/-! The injective construction of derived Hom, conditional on enough K-injective resolutions. -/

universe u v

open CategoryTheory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

def kInjectiveHomStrictFamily :
    KInjectiveCategory A ⥤ (LeftModule A)ᵒᵖ ⥤ DerivedCategory (ModuleCat R) :=
  ((homotopyKInjective A).ι ⋙ (moduleHomHomotopyFunctor A).flip) ⋙
    (Functor.whiskeringLeft (LeftModule A)ᵒᵖ (ModuleHomotopyCategory A)ᵒᵖ
      (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ))).obj (toModuleHomotopy A).op ⋙
    (Functor.whiskeringRight (LeftModule A)ᵒᵖ
      (HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)) (DerivedCategory (ModuleCat R))).obj
        DerivedCategory.Qh

theorem kInjectiveHomStrictFamily_inverts (I : KInjectiveCategory A) :
    (quasiIsomorphisms A).op.IsInvertedBy ((kInjectiveHomStrictFamily A).obj I) := by
  intro M N f hf
  let i : LeftModule A := I.obj.as
  have hi : IsKInjective i := (isKInjective_iff i).2 I.property
  haveI := moduleHomPrecomp_quasiIso f.unop hf i hi
  change IsIso (DerivedCategory.Qh.map
    ((HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)).map
      (moduleHomPrecomp f.unop i)))
  apply (NatIso.isIso_map_iff (DerivedCategory.quotientCompQhIso (ModuleCat R))
    (moduleHomPrecomp f.unop i)).1
  change IsIso (DerivedCategory.Q.map (moduleHomPrecomp f.unop i))
  infer_instance

def kInjectiveHomInvertingFamily :
    KInjectiveCategory A ⥤ (quasiIsomorphisms A).op.FunctorsInverting
      (DerivedCategory (ModuleCat R)) :=
  ObjectProperty.lift _ (kInjectiveHomStrictFamily A)
    (kInjectiveHomStrictFamily_inverts A)

def kInjectiveHomDerivedFamily :
    KInjectiveCategory A ⥤ (Derived A)ᵒᵖ ⥤ DerivedCategory (ModuleCat R) :=
  kInjectiveHomInvertingFamily A ⋙
    (Localization.functorEquivalence (toDerived A).op (quasiIsomorphisms A).op
      (DerivedCategory (ModuleCat R))).inverse

def kInjectiveHomDerivedFamilyFactors (I : KInjectiveCategory A) :
    (toDerived A).op ⋙ (kInjectiveHomDerivedFamily A).obj I ≅
      (kInjectiveHomStrictFamily A).obj I :=
  Localization.fac _ (kInjectiveHomStrictFamily_inverts A I) (toDerived A).op

def kInjectiveHomDerivedFamilyFactorsNat :
    kInjectiveHomDerivedFamily A ⋙
        (Functor.whiskeringLeft (LeftModule A)ᵒᵖ (Derived A)ᵒᵖ
          (DerivedCategory (ModuleCat R))).obj (toDerived A).op ≅
      kInjectiveHomStrictFamily A :=
  localizationFamilyFactors (toDerived A).op (quasiIsomorphisms A).op
    (kInjectiveHomInvertingFamily A)

def kInjectiveStrictDerivedEquivalence (h : HasEnoughKInjectives A) :
    KInjectiveCategory A ≌ Derived A :=
  (kInjectiveDerivedEquivalence A h).trans (derivedEquivalence A).symm

def injectiveRHomFlip (h : HasEnoughKInjectives A) :
    Derived A ⥤ (Derived A)ᵒᵖ ⥤ DerivedCategory (ModuleCat R) :=
  (kInjectiveStrictDerivedEquivalence A h).inverse ⋙ kInjectiveHomDerivedFamily A

def injectiveRHom (h : HasEnoughKInjectives A) :
    (Derived A)ᵒᵖ ⥤ Derived A ⥤ DerivedCategory (ModuleCat R) :=
  (injectiveRHomFlip A h).flip

def injectiveRHomFlipFactors (h : HasEnoughKInjectives A) :
    (kInjectiveStrictDerivedEquivalence A h).functor ⋙ injectiveRHomFlip A h ≅
      kInjectiveHomDerivedFamily A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (kInjectiveStrictDerivedEquivalence A h).unitIso.symm _ ≪≫
      Functor.leftUnitor _

end DGAlgebra
