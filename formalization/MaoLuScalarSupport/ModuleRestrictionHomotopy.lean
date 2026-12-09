import MaoLuScalarSupport.ModuleRestrictionCochain
import MaoLuScalarSupport.ModuleCohomologyLinear

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

instance restrictScalars_additive (u : A ⟶ B) : (restrictScalars u).Additive where
  map_add := by
    intro X Y f g
    apply Mod_.hom_ext
    change (f + g).hom = (((restrictScalars u).map f) + ((restrictScalars u).map g)).hom
    rw [leftModule_add_hom, leftModule_add_hom]
    rfl

instance restrictScalars_linear (u : A ⟶ B) : (restrictScalars u).Linear R where
  map_smul f r := by
    apply Mod_.hom_ext
    change (r • f).hom = (r • (restrictScalars u).map f).hom
    rw [leftModule_smul_hom, leftModule_smul_hom]
    rfl

def restrictScalarsHomotopy (u : A ⟶ B) : ModuleHomotopyCategory B ⥤ ModuleHomotopyCategory A :=
  CategoryTheory.Quotient.lift (moduleHomotopyRelation B) (restrictScalars u ⋙ toModuleHomotopy A)
    (fun _ _ _ _ h => (toModuleHomotopy_map_eq_iff A _ _).2 (h.restrictScalars u))

def restrictScalarsHomotopyFactors (u : A ⟶ B) :
    toModuleHomotopy B ⋙ restrictScalarsHomotopy u ≅ restrictScalars u ⋙ toModuleHomotopy A :=
  CategoryTheory.Quotient.lift.isLift _ _ _

instance restrictScalarsHomotopy_additive (u : A ⟶ B) : (restrictScalarsHomotopy u).Additive where
  map_add := by
    rintro ⟨M⟩ ⟨N⟩ f g
    obtain ⟨f, rfl⟩ := (toModuleHomotopy B).map_surjective f
    obtain ⟨g, rfl⟩ := (toModuleHomotopy B).map_surjective g
    rw [← Functor.map_add]
    change (toModuleHomotopy A).map ((restrictScalars u).map (f + g)) = _
    rw [(restrictScalars u).map_add, (toModuleHomotopy A).map_add]
    rfl

instance restrictScalarsHomotopy_linear (u : A ⟶ B) : (restrictScalarsHomotopy u).Linear R where
  map_smul := by
    rintro ⟨M⟩ ⟨N⟩ f r
    obtain ⟨f, rfl⟩ := (toModuleHomotopy B).map_surjective f
    rw [← (toModuleHomotopy B).map_smul]
    change (toModuleHomotopy A).map ((restrictScalars u).map (r • f)) = _
    rw [(restrictScalars u).map_smul, (toModuleHomotopy A).map_smul]
    rfl

theorem restrictScalarsHomotopy_quasiIso (u : A ⟶ B) {M N : ModuleHomotopyCategory B}
    (f : M ⟶ N) (hf : homotopyQuasiIsomorphisms B f) :
    homotopyQuasiIsomorphisms A ((restrictScalarsHomotopy u).map f) := by
  rcases M with ⟨M⟩
  rcases N with ⟨N⟩
  obtain ⟨f, rfl⟩ := (toModuleHomotopy B).map_surjective f
  exact (toModuleHomotopy_mem_quasiIso_iff A ((restrictScalars u).map f)).2
    ((toModuleHomotopy_mem_quasiIso_iff B f).1 hf)

theorem restrictScalarsHomotopy_inverts (u : A ⟶ B) :
    (homotopyQuasiIsomorphisms B).IsInvertedBy (restrictScalarsHomotopy u ⋙ homotopyToDerived A) :=
  fun _ _ f hf => Localization.inverts (homotopyToDerived A) (homotopyQuasiIsomorphisms A)
    ((restrictScalarsHomotopy u).map f) (restrictScalarsHomotopy_quasiIso u f hf)

def homotopyDerivedRestrictScalars (u : A ⟶ B) : HomotopyDerived B ⥤ HomotopyDerived A :=
  Localization.lift (restrictScalarsHomotopy u ⋙ homotopyToDerived A)
    (restrictScalarsHomotopy_inverts u) (homotopyToDerived B)

def homotopyDerivedRestrictScalarsFactors (u : A ⟶ B) :
    homotopyToDerived B ⋙ homotopyDerivedRestrictScalars u ≅
      restrictScalarsHomotopy u ⋙ homotopyToDerived A :=
  Localization.fac (restrictScalarsHomotopy u ⋙ homotopyToDerived A)
    (restrictScalarsHomotopy_inverts u) (homotopyToDerived B)

instance homotopyDerivedRestrictScalars_linear (u : A ⟶ B) :
    (homotopyDerivedRestrictScalars u).Linear R := by
  letI : Localization.Lifting (homotopyToDerived B) (homotopyQuasiIsomorphisms B)
      (restrictScalarsHomotopy u ⋙ homotopyToDerived A) (homotopyDerivedRestrictScalars u) :=
    ⟨homotopyDerivedRestrictScalarsFactors u⟩
  exact (Localization.functor_linear_iff (homotopyToDerived B) (homotopyQuasiIsomorphisms B) R
    (restrictScalarsHomotopy u ⋙ homotopyToDerived A) (homotopyDerivedRestrictScalars u)).1 inferInstance

instance derivedRestrictScalars_linear (u : A ⟶ B) : (derivedRestrictScalars u).Linear R := by
  letI : Localization.Lifting (toDerived B) (quasiIsomorphisms B)
      (restrictScalars u ⋙ toDerived A) (derivedRestrictScalars u) := ⟨derivedRestrictScalarsFactors u⟩
  exact (Localization.functor_linear_iff (toDerived B) (quasiIsomorphisms B) R
    (restrictScalars u ⋙ toDerived A) (derivedRestrictScalars u)).1 inferInstance

instance homotopyDerivedRestrictScalars_additive (u : A ⟶ B) :
    (homotopyDerivedRestrictScalars u).Additive := by
  letI : (homotopyToDerived B ⋙ homotopyDerivedRestrictScalars u).Additive :=
    Functor.additive_of_iso (homotopyDerivedRestrictScalarsFactors u).symm
  exact (Localization.functor_additive_iff (homotopyToDerived B) (homotopyQuasiIsomorphisms B)
    (homotopyDerivedRestrictScalars u)).2 inferInstance

end DGAlgebra
