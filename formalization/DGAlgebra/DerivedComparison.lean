import DGAlgebra.ModuleCylinder
import DGAlgebra.HomotopyDerived
import DGAlgebra.ModuleShiftDerived
import Mathlib.CategoryTheory.Localization.Quotient
import Mathlib.CategoryTheory.Shift.Adjunction

/-! Comparison of localization of strict DG modules and localization of K(A). -/

universe u v w

open CategoryTheory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

theorem ModuleHomotopic.map_eq_of_inverts_quasiIso {E : Type v} [Category.{w} E]
    (F : LeftModule A ⥤ E) (hF : (quasiIsomorphisms A).IsInvertedBy F)
    {M N : LeftModule A} {f g : M ⟶ N} (h : ModuleHomotopic f g) : F.map f = F.map g :=
  h.map_eq_of_inverts_cylinder F (fun M => hF _ (moduleCylinderπ_quasiIso M))

theorem toDerived_map_eq_of_moduleHomotopic {M N : LeftModule A} {f g : M ⟶ N}
    (h : ModuleHomotopic f g) : (toDerived A).map f = (toDerived A).map g :=
  h.map_eq_of_inverts_quasiIso (toDerived A)
    (Localization.inverts (toDerived A) (quasiIsomorphisms A))

variable (A)

theorem moduleHomotopy_factorsThroughLocalization :
    (moduleHomotopyRelation A).FactorsThroughLocalization (quasiIsomorphisms A) := by
  intro M N f g h
  exact toDerived_map_eq_of_moduleHomotopic h

theorem quasiIsomorphisms_eq_homotopy_inverseImage :
    quasiIsomorphisms A = (homotopyQuasiIsomorphisms A).inverseImage (toModuleHomotopy A) := by
  funext M N f
  exact propext (toModuleHomotopy_mem_quasiIso_iff A f).symm

instance strictToHomotopyDerived_isLocalization :
    (strictToHomotopyDerived A).IsLocalization (quasiIsomorphisms A) :=
  Functor.IsLocalization.mk' _ _
    ((moduleHomotopy_factorsThroughLocalization A).strictUniversalPropertyFixedTarget'
      (quasiIsomorphisms_eq_homotopy_inverseImage A) _)
    ((moduleHomotopy_factorsThroughLocalization A).strictUniversalPropertyFixedTarget'
      (quasiIsomorphisms_eq_homotopy_inverseImage A) _)

/-- Both constructions of the derived category of general DG A-modules are equivalent. -/
def derivedEquivalence : Derived A ≌ HomotopyDerived A :=
  Localization.uniq (toDerived A) (strictToHomotopyDerived A) (quasiIsomorphisms A)

def derivedEquivalenceFunctorFactors :
    toDerived A ⋙ (derivedEquivalence A).functor ≅ strictToHomotopyDerived A :=
  Localization.compUniqFunctor (toDerived A) (strictToHomotopyDerived A) (quasiIsomorphisms A)

def derivedEquivalenceInverseFactors :
    strictToHomotopyDerived A ⋙ (derivedEquivalence A).inverse ≅ toDerived A :=
  Localization.compUniqInverse (toDerived A) (strictToHomotopyDerived A) (quasiIsomorphisms A)

instance derivedEquivalenceFunctor_commShift : (derivedEquivalence A).functor.CommShift ℤ := by
  letI : Localization.Lifting (toDerived A) (quasiIsomorphisms A)
      (strictToHomotopyDerived A) (derivedEquivalence A).functor :=
    ⟨derivedEquivalenceFunctorFactors A⟩
  exact Functor.commShiftOfLocalization (toDerived A) (quasiIsomorphisms A) ℤ
    (strictToHomotopyDerived A) (derivedEquivalence A).functor

instance derivedEquivalenceInverse_commShift : (derivedEquivalence A).inverse.CommShift ℤ :=
  (derivedEquivalence A).commShiftInverse ℤ

instance derivedEquivalence_commShift : (derivedEquivalence A).CommShift ℤ :=
  (derivedEquivalence A).commShift_of_functor ℤ

def homotopyModuleCohomologyFactors (n : ℤ) :
    toModuleHomotopy A ⋙ homotopyModuleCohomology A n ≅ moduleCohomology A n :=
  CategoryTheory.Quotient.lift.isLift _ _ _

def derivedEquivalenceCohomologyPrecompIso (n : ℤ) :
    toDerived A ⋙ ((derivedEquivalence A).functor ⋙ homotopyDerivedCohomology A n) ≅
      toDerived A ⋙ derivedCohomology A n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedEquivalenceFunctorFactors A)
      (homotopyDerivedCohomology A n) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (toModuleHomotopy A) (homotopyDerivedCohomologyFactors A n) ≪≫
    homotopyModuleCohomologyFactors A n ≪≫ (derivedCohomologyFactors A n).symm

def derivedEquivalenceCohomologyIso (n : ℤ) :
    (derivedEquivalence A).functor ⋙ homotopyDerivedCohomology A n ≅ derivedCohomology A n :=
  Localization.liftNatIso (toDerived A) (quasiIsomorphisms A)
    (toDerived A ⋙ ((derivedEquivalence A).functor ⋙ homotopyDerivedCohomology A n))
    (toDerived A ⋙ derivedCohomology A n) _ _ (derivedEquivalenceCohomologyPrecompIso A n)

end DGAlgebra
