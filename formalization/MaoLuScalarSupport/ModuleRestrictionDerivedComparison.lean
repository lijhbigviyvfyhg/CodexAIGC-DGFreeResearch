import MaoLuScalarSupport.ModuleRestrictionTriangulated
import MaoLuScalarSupport.ModuleRestrictionCohomology
import DGAlgebra.DerivedTriangulated
import MaoLuScalarSupport.CommShiftPrecomposition

universe u
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Pretriangulated
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def strictToHomotopyDerivedRestrictScalarsFactors (u : A ⟶ B) :
    strictToHomotopyDerived B ⋙ homotopyDerivedRestrictScalars u ≅
      restrictScalars u ⋙ strictToHomotopyDerived A :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (toModuleHomotopy B) (homotopyDerivedRestrictScalarsFactors u) ≪≫
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (restrictScalarsHomotopyFactors u) (homotopyToDerived A) ≪≫
          Functor.associator _ _ _

def derivedRestrictScalarsToBookPreIso (u : A ⟶ B) :
    toDerived B ⋙ (derivedRestrictScalars u ⋙ (derivedEquivalence A).functor) ≅
      restrictScalars u ⋙ strictToHomotopyDerived A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedRestrictScalarsFactors u) (derivedEquivalence A).functor ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (restrictScalars u) (derivedEquivalenceFunctorFactors A)

def homotopyDerivedRestrictScalarsToBookPreIso (u : A ⟶ B) :
    toDerived B ⋙ ((derivedEquivalence B).functor ⋙ homotopyDerivedRestrictScalars u) ≅
      restrictScalars u ⋙ strictToHomotopyDerived A :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedEquivalenceFunctorFactors B) (homotopyDerivedRestrictScalars u) ≪≫
      strictToHomotopyDerivedRestrictScalarsFactors u

def derivedRestrictScalarsComparisonIso (u : A ⟶ B) :
    derivedRestrictScalars u ⋙ (derivedEquivalence A).functor ≅
      (derivedEquivalence B).functor ⋙ homotopyDerivedRestrictScalars u := by
  letI := Localization.full_whiskeringLeft (toDerived B) (quasiIsomorphisms B) (HomotopyDerived A)
  letI := Localization.faithful_whiskeringLeft (toDerived B) (quasiIsomorphisms B) (HomotopyDerived A)
  exact ((Functor.whiskeringLeft (LeftModule B) (Derived B) (HomotopyDerived A)).obj
    (toDerived B)).preimageIso
      (derivedRestrictScalarsToBookPreIso u ≪≫ (homotopyDerivedRestrictScalarsToBookPreIso u).symm)

instance derivedRestrictScalars_additive (u : A ⟶ B) : (derivedRestrictScalars u).Additive := by
  letI : (derivedRestrictScalars u ⋙ (derivedEquivalence A).functor).Additive :=
    Functor.additive_of_iso (derivedRestrictScalarsComparisonIso u).symm
  exact Functor.additive_of_comp_faithful _ (derivedEquivalence A).functor

def derivedRestrictScalarsLifting (u : A ⟶ B) :
    Localization.Lifting (toDerived B) (quasiIsomorphisms B)
      (restrictScalars u ⋙ toDerived A) (derivedRestrictScalars u) :=
  ⟨derivedRestrictScalarsFactors u⟩

instance derivedRestrictScalars_commShift (u : A ⟶ B) :
    (derivedRestrictScalars u).CommShift ℤ := by
  letI := derivedRestrictScalarsLifting u
  exact Functor.commShiftOfLocalization (toDerived B) (quasiIsomorphisms B) ℤ
    (restrictScalars u ⋙ toDerived A) (derivedRestrictScalars u)

instance derivedRestrictScalarsFactors_commShift (u : A ⟶ B) :
    NatTrans.CommShift (derivedRestrictScalarsFactors u).hom ℤ := by
  letI := derivedRestrictScalarsLifting u
  exact NatTrans.commShift_iso_hom_of_localization (toDerived B) (quasiIsomorphisms B) ℤ
    (restrictScalars u ⋙ toDerived A) (derivedRestrictScalars u)

instance strictToHomotopyDerivedRestrictScalarsFactors_commShift (u : A ⟶ B) :
    NatTrans.CommShift (strictToHomotopyDerivedRestrictScalarsFactors u).hom ℤ := by
  dsimp only [strictToHomotopyDerivedRestrictScalarsFactors, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

instance derivedRestrictScalarsToBookPreIso_commShift (u : A ⟶ B) :
    NatTrans.CommShift (derivedRestrictScalarsToBookPreIso u).hom ℤ := by
  dsimp only [derivedRestrictScalarsToBookPreIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

instance homotopyDerivedRestrictScalarsToBookPreIso_commShift (u : A ⟶ B) :
    NatTrans.CommShift (homotopyDerivedRestrictScalarsToBookPreIso u).hom ℤ := by
  dsimp only [homotopyDerivedRestrictScalarsToBookPreIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

instance derivedRestrictScalarsComparisonIso_commShift (u : A ⟶ B) :
    NatTrans.CommShift (derivedRestrictScalarsComparisonIso u).hom ℤ := by
  have he : Functor.whiskerLeft (toDerived B) (derivedRestrictScalarsComparisonIso u).hom =
      (derivedRestrictScalarsToBookPreIso u ≪≫ (homotopyDerivedRestrictScalarsToBookPreIso u).symm).hom := by
    letI := Localization.full_whiskeringLeft (toDerived B) (quasiIsomorphisms B) (HomotopyDerived A)
    letI := Localization.faithful_whiskeringLeft (toDerived B) (quasiIsomorphisms B) (HomotopyDerived A)
    exact ((Functor.whiskeringLeft (LeftModule B) (Derived B) (HomotopyDerived A)).obj
      (toDerived B)).map_preimage _
  letI : NatTrans.CommShift (Functor.whiskerLeft (toDerived B) (derivedRestrictScalarsComparisonIso u).hom) ℤ := by
    rw [he]
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  exact commShift_of_localization_precomposition (toDerived B) (quasiIsomorphisms B) _ ℤ

instance derivedRestrictScalars_isTriangulated (u : A ⟶ B) :
    (derivedRestrictScalars u).IsTriangulated := by
  letI : (derivedRestrictScalars u ⋙ (derivedEquivalence A).functor).IsTriangulated :=
    (Functor.isTriangulated_iff_of_iso (derivedRestrictScalarsComparisonIso u)).2 inferInstance
  constructor
  intro T hT
  change (derivedEquivalence A).functor.mapTriangle.obj
    ((derivedRestrictScalars u).mapTriangle.obj T) ∈ distTriang (HomotopyDerived A)
  exact isomorphic_distinguished _
    ((derivedRestrictScalars u ⋙ (derivedEquivalence A).functor).map_distinguished T hT) _
    ((Functor.mapTriangleCompIso (derivedRestrictScalars u) (derivedEquivalence A).functor).symm.app T)

end DGAlgebra
