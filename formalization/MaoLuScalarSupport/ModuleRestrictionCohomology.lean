import MaoLuScalarSupport.ModuleRestrictionEnriched

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def restrictScalarsHomotopyCohomologyIso (u : A ⟶ B) (n : ℤ) :
    restrictScalarsHomotopy u ⋙ homotopyModuleCohomology A n ≅ homotopyModuleCohomology B n :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    rintro ⟨M⟩ ⟨N⟩ f
    obtain ⟨f, rfl⟩ := (toModuleHomotopy B).map_surjective f
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.comp_id, Category.id_comp]
    rfl)

def homotopyDerivedRestrictScalarsCohomologyPreIso (u : A ⟶ B) (n : ℤ) :
    homotopyToDerived B ⋙ (homotopyDerivedRestrictScalars u ⋙ homotopyDerivedCohomology A n) ≅
      homotopyToDerived B ⋙ homotopyDerivedCohomology B n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (homotopyDerivedRestrictScalarsFactors u) (homotopyDerivedCohomology A n) ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (restrictScalarsHomotopy u) (homotopyDerivedCohomologyFactors A n) ≪≫
          restrictScalarsHomotopyCohomologyIso u n ≪≫ (homotopyDerivedCohomologyFactors B n).symm

def homotopyDerivedRestrictScalarsCohomologyIso (u : A ⟶ B) (n : ℤ) :
    homotopyDerivedRestrictScalars u ⋙ homotopyDerivedCohomology A n ≅ homotopyDerivedCohomology B n := by
  letI := Localization.full_whiskeringLeft (homotopyToDerived B) (homotopyQuasiIsomorphisms B) (ModuleCat R)
  letI := Localization.faithful_whiskeringLeft (homotopyToDerived B) (homotopyQuasiIsomorphisms B) (ModuleCat R)
  exact ((Functor.whiskeringLeft (ModuleHomotopyCategory B) (HomotopyDerived B) (ModuleCat R)).obj
      (homotopyToDerived B)).preimageIso (homotopyDerivedRestrictScalarsCohomologyPreIso u n)

def derivedRestrictScalarsCohomologyPreIso (u : A ⟶ B) (n : ℤ) :
    toDerived B ⋙ (derivedRestrictScalars u ⋙ derivedCohomology A n) ≅
      toDerived B ⋙ derivedCohomology B n :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedRestrictScalarsFactors u) (derivedCohomology A n) ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (restrictScalars u) (derivedCohomologyFactors A n) ≪≫
          eqToIso (restriction_moduleCohomology u n) ≪≫ (derivedCohomologyFactors B n).symm

def derivedRestrictScalarsCohomologyIso (u : A ⟶ B) (n : ℤ) :
    derivedRestrictScalars u ⋙ derivedCohomology A n ≅ derivedCohomology B n := by
  letI := Localization.full_whiskeringLeft (toDerived B) (quasiIsomorphisms B) (ModuleCat R)
  letI := Localization.faithful_whiskeringLeft (toDerived B) (quasiIsomorphisms B) (ModuleCat R)
  exact ((Functor.whiskeringLeft (LeftModule B) (Derived B) (ModuleCat R)).obj (toDerived B)).preimageIso
    (derivedRestrictScalarsCohomologyPreIso u n)

theorem homotopyDerivedRestrictScalars_isIso_iff (u : A ⟶ B) {X Y : HomotopyDerived B} (f : X ⟶ Y) :
    IsIso ((homotopyDerivedRestrictScalars u).map f) ↔ IsIso f := by
  constructor
  · intro hf
    letI := hf
    apply (homotopyDerived_cohomology_detects_isIso B f).2
    intro n
    exact (NatIso.isIso_map_iff (homotopyDerivedRestrictScalarsCohomologyIso u n) f).1
      (inferInstanceAs (IsIso ((homotopyDerivedCohomology A n).map
        ((homotopyDerivedRestrictScalars u).map f))))
  · intro hf
    letI := hf
    infer_instance

theorem derivedRestrictScalars_isIso_iff (u : A ⟶ B) {X Y : Derived B} (f : X ⟶ Y) :
    IsIso ((derivedRestrictScalars u).map f) ↔ IsIso f := by
  constructor
  · intro hf
    letI := hf
    apply (derivedCohomology_detects_isIso B f).2
    intro n
    exact (NatIso.isIso_map_iff (derivedRestrictScalarsCohomologyIso u n) f).1
      (inferInstanceAs (IsIso ((derivedCohomology A n).map ((derivedRestrictScalars u).map f))))
  · intro hf
    letI := hf
    infer_instance

instance homotopyDerivedRestrictScalars_reflectsIsomorphisms (u : A ⟶ B) :
    (homotopyDerivedRestrictScalars u).ReflectsIsomorphisms where
  reflects f := (homotopyDerivedRestrictScalars_isIso_iff u f).1 inferInstance

instance derivedRestrictScalars_reflectsIsomorphisms (u : A ⟶ B) :
    (derivedRestrictScalars u).ReflectsIsomorphisms where
  reflects f := (derivedRestrictScalars_isIso_iff u f).1 inferInstance

theorem homotopyDerivedRestrictScalars_isZero_iff (u : A ⟶ B) (X : HomotopyDerived B) :
    Limits.IsZero ((homotopyDerivedRestrictScalars u).obj X) ↔ Limits.IsZero X := by
  rw [homotopyDerived_isZero_iff, homotopyDerived_isZero_iff]
  exact forall_congr' (fun n => ((homotopyDerivedRestrictScalarsCohomologyIso u n).app X).isZero_iff)

theorem derivedRestrictScalars_isZero_iff (u : A ⟶ B) (X : Derived B) :
    Limits.IsZero ((derivedRestrictScalars u).obj X) ↔ Limits.IsZero X := by
  rw [derived_isZero_iff, derived_isZero_iff]
  exact forall_congr' (fun n => ((derivedRestrictScalarsCohomologyIso u n).app X).isZero_iff)

end DGAlgebra
