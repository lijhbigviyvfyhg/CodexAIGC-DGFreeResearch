import MaoLuFiniteCells.OrdinaryHomotopyExact
import MaoLuFiniteCells.DGFiniteRetract

namespace MaoLuFiniteCells
open CategoryTheory CategoryTheory.Pretriangulated HomologicalComplex DGAlgebra
open MaoLuKoszulDual MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
local instance ordinaryExactFunctorDerivedCategory : HasDerivedCategory.{1} (ModuleCat.{0} S) := HasDerivedCategory.standard _

theorem homotopyOrdinaryInput_inverts :
    (homotopyQuasiIsomorphisms (constantAlgebra (R := R) S)).IsInvertedBy homotopyOrdinaryInput := by
  intro X Y f hf
  obtain ⟨f,rfl⟩ := (toModuleHomotopy (constantAlgebra (R := R) S)).map_surjective f
  exact ordinaryDerivedInput_inverts f ((toModuleHomotopy_mem_quasiIso_iff _ _).1 hf)

def homotopyDerivedOrdinary : HomotopyDerived (constantAlgebra (R := R) S)⥤DerivedCategory (ModuleCat.{0} S) :=
  Localization.lift homotopyOrdinaryInput homotopyOrdinaryInput_inverts (homotopyToDerived (constantAlgebra S))

def homotopyDerivedOrdinaryFactors : homotopyToDerived (constantAlgebra (R := R) S)⋙
    homotopyDerivedOrdinary≅homotopyOrdinaryInput :=
  Localization.fac _ homotopyOrdinaryInput_inverts _

def homotopyDerivedOrdinaryLifting : Localization.Lifting (homotopyToDerived (constantAlgebra (R := R) S))
    (homotopyQuasiIsomorphisms (constantAlgebra S)) homotopyOrdinaryInput homotopyDerivedOrdinary :=
  ⟨homotopyDerivedOrdinaryFactors⟩

instance homotopyDerivedOrdinary_commShift : (homotopyDerivedOrdinary (R := R) (S := S)).CommShift ℤ := by
  letI := homotopyDerivedOrdinaryLifting (R := R) (S := S)
  exact Functor.commShiftOfLocalization (homotopyToDerived (constantAlgebra S))
    (homotopyQuasiIsomorphisms (constantAlgebra S)) ℤ homotopyOrdinaryInput homotopyDerivedOrdinary

instance homotopyDerivedOrdinaryFactors_commShift :
    NatTrans.CommShift (homotopyDerivedOrdinaryFactors (R := R) (S := S)).hom ℤ := by
  letI := homotopyDerivedOrdinaryLifting (R := R) (S := S)
  exact NatTrans.commShift_iso_hom_of_localization (homotopyToDerived (constantAlgebra S))
    (homotopyQuasiIsomorphisms (constantAlgebra S)) ℤ homotopyOrdinaryInput homotopyDerivedOrdinary

instance homotopyDerivedOrdinary_additive : (homotopyDerivedOrdinary (R := R) (S := S)).Additive := by
  letI := homotopyDerivedOrdinaryLifting (R := R) (S := S)
  letI : (homotopyToDerived (constantAlgebra (R := R) S)⋙homotopyDerivedOrdinary).Additive :=
    Functor.additive_of_iso (homotopyDerivedOrdinaryFactors (R := R) (S := S)).symm
  exact (Localization.functor_additive_iff (homotopyToDerived (constantAlgebra S))
    (homotopyQuasiIsomorphisms (constantAlgebra S)) homotopyDerivedOrdinary).2 inferInstance

instance homotopyDerivedOrdinary_exact : (homotopyDerivedOrdinary (R := R) (S := S)).IsTriangulated := by
  exact Functor.isTriangulated_of_precomp_iso homotopyDerivedOrdinaryFactors

def exactOrdinaryFunctor : Derived (constantAlgebra (R := R) S)⥤DerivedCategory (ModuleCat.{0} S) :=
  (derivedEquivalence (constantAlgebra S)).functor⋙homotopyDerivedOrdinary

instance exactOrdinaryFunctor_commShift : (exactOrdinaryFunctor (R := R) (S := S)).CommShift ℤ :=
  inferInstanceAs (((derivedEquivalence (constantAlgebra (R := R) S)).functor⋙homotopyDerivedOrdinary).CommShift ℤ)

instance exactOrdinaryFunctor_additive : (exactOrdinaryFunctor (R := R) (S := S)).Additive :=
  inferInstanceAs (((derivedEquivalence (constantAlgebra (R := R) S)).functor⋙homotopyDerivedOrdinary).Additive)

instance exactOrdinaryFunctor_exact : (exactOrdinaryFunctor (R := R) (S := S)).IsTriangulated :=
  inferInstanceAs (((derivedEquivalence (constantAlgebra (R := R) S)).functor⋙homotopyDerivedOrdinary).IsTriangulated)

def exactOrdinaryFactors : toDerived (constantAlgebra (R := R) S)⋙exactOrdinaryFunctor≅signedOrdinaryInput :=
  (Functor.associator _ _ _).symm≪≫
    Functor.isoWhiskerRight (derivedEquivalenceFunctorFactors (constantAlgebra S)) _≪≫
    Functor.associator _ _ _≪≫
    Functor.isoWhiskerLeft (toModuleHomotopy (constantAlgebra S)) homotopyDerivedOrdinaryFactors≪≫
    homotopyOrdinaryInputFactors

def exactOrdinaryComparison : exactOrdinaryFunctor (R := R) (S := S)≅ordinaryDerivedEquivalence.functor :=
  Localization.liftNatIso (toDerived (constantAlgebra S)) (quasiIsomorphisms (constantAlgebra S))
    _ _ _ _ (exactOrdinaryFactors≪≫ordinaryDerivedEquivalenceFactors.symm)

end
end MaoLuFiniteCells
