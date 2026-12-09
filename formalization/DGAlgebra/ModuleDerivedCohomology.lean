import DGAlgebra.ModuleDerivedFractions
import DGAlgebra.DerivedAdditive

/-! Exact derived cohomology and detection results for both localization models. -/

universe u

open CategoryTheory Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance homotopyToDerived_mapArrow_essSurj : (homotopyToDerived A).mapArrow.EssSurj :=
  Localization.essSurj_mapArrow (homotopyToDerived A) (homotopyQuasiIsomorphisms A)

instance homotopyDerivedCohomology_isHomological (n : ℤ) :
    (homotopyDerivedCohomology A n).IsHomological :=
  Functor.isHomological_of_localization (homotopyToDerived A)
    (homotopyDerivedCohomology A n) (homotopyModuleCohomology A n)
    (homotopyDerivedCohomologyFactors A n)

theorem homotopyDerived_isZero_iff (X : HomotopyDerived A) :
    IsZero X ↔ ∀ n : ℤ, IsZero ((homotopyDerivedCohomology A n).obj X) := by
  constructor
  · intro hX n
    exact (homotopyDerivedCohomology A n).map_isZero hX
  · intro hX
    let z : (0 : HomotopyDerived A) ⟶ X := 0
    have hz : ∀ n : ℤ, IsIso ((homotopyDerivedCohomology A n).map z) := by
      intro n
      exact ⟨⟨0,
        ((homotopyDerivedCohomology A n).map_isZero (isZero_zero _)).eq_of_src _ _,
        (hX n).eq_of_src _ _⟩⟩
    haveI : IsIso z := (homotopyDerived_cohomology_detects_isIso A z).2 hz
    exact (isZero_zero (HomotopyDerived A)).of_iso (asIso z).symm

theorem derivedCohomology_detects_isIso {X Y : Derived A} (f : X ⟶ Y) :
    IsIso f ↔ ∀ n : ℤ, IsIso ((derivedCohomology A n).map f) := by
  constructor
  · intro hf n
    letI := hf
    infer_instance
  · intro hf
    have hEf : ∀ n : ℤ, IsIso ((homotopyDerivedCohomology A n).map
        ((derivedEquivalence A).functor.map f)) := by
      intro n
      exact (NatIso.isIso_map_iff (derivedEquivalenceCohomologyIso A n) f).2 (hf n)
    haveI : IsIso ((derivedEquivalence A).functor.map f) :=
      (homotopyDerived_cohomology_detects_isIso A _).2 hEf
    exact isIso_of_reflects_iso f (derivedEquivalence A).functor

theorem derived_isZero_iff (X : Derived A) :
    IsZero X ↔ ∀ n : ℤ, IsZero ((derivedCohomology A n).obj X) := by
  have hZ : IsZero X ↔ IsZero ((derivedEquivalence A).functor.obj X) := by
    simp only [IsZero.iff_id_eq_zero]
    rw [← CategoryTheory.Functor.map_id (derivedEquivalence A).functor X]
    exact (Functor.map_eq_zero_iff (derivedEquivalence A).functor).symm
  exact hZ.trans ((homotopyDerived_isZero_iff A _).trans
    (forall_congr' (fun n => ((derivedEquivalenceCohomologyIso A n).app X).isZero_iff)))

end DGAlgebra
