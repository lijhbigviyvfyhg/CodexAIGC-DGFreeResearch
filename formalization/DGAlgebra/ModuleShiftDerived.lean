import DGAlgebra.ModuleShiftStructure
import DGAlgebra.HomotopyDerived
import Mathlib.CategoryTheory.Shift.Quotient
import Mathlib.CategoryTheory.Shift.Localization

/-! Coherent integer shifts on K(A) and on both localization models of D(A). -/

universe u

open CategoryTheory

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] (A : Algebra R)

instance moduleHomotopyRelation_shift : (moduleHomotopyRelation A).IsCompatibleWithShift ℤ where
  condition := by
    intro n M N f g h
    exact h.moduleShift n

instance moduleHomotopyHasShift : HasShift (ModuleHomotopyCategory A) ℤ :=
  inferInstanceAs (HasShift (CategoryTheory.Quotient (moduleHomotopyRelation A)) ℤ)

instance toModuleHomotopy_commShift : (toModuleHomotopy A).CommShift ℤ :=
  CategoryTheory.Quotient.functor_commShift (moduleHomotopyRelation A) ℤ

instance toModuleHomotopy_essSurj : (toModuleHomotopy A).EssSurj :=
  inferInstanceAs ((CategoryTheory.Quotient.functor (moduleHomotopyRelation A)).EssSurj)

instance homotopyShift_additive (n : ℤ) :
    (shiftFunctor (ModuleHomotopyCategory A) n).Additive := by
  letI : (toModuleHomotopy A ⋙ shiftFunctor (ModuleHomotopyCategory A) n).Additive :=
    Functor.additive_of_iso ((toModuleHomotopy A).commShiftIso n)
  exact Functor.additive_of_full_essSurj_comp (toModuleHomotopy A) _

set_option maxHeartbeats 1200000 in
theorem homotopyShift_quasiIso_iff {M N : ModuleHomotopyCategory A} (f : M ⟶ N) (n : ℤ) :
    homotopyQuasiIsomorphisms A ((shiftFunctor (ModuleHomotopyCategory A) n).map f) ↔
      homotopyQuasiIsomorphisms A f := by
  rcases M with ⟨M⟩
  rcases N with ⟨N⟩
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
  calc
    _ ↔ homotopyQuasiIsomorphisms A
        ((toModuleHomotopy A).map ((moduleShiftFunctor (A := A) n).map f)) := by
      change (∀ i : ℤ, IsIso ((homotopyModuleCohomology A i).map
        ((shiftFunctor (ModuleHomotopyCategory A) n).map ((toModuleHomotopy A).map f)))) ↔
          ∀ i : ℤ, IsIso ((homotopyModuleCohomology A i).map
            ((toModuleHomotopy A).map ((moduleShiftFunctor (A := A) n).map f)))
      exact forall_congr' (fun i => (NatIso.isIso_map_iff
        (Functor.isoWhiskerRight ((toModuleHomotopy A).commShiftIso n)
          (homotopyModuleCohomology A i)) f).symm)
    _ ↔ IsQuasiIso ((moduleShiftFunctor (A := A) n).map f) :=
      toModuleHomotopy_mem_quasiIso_iff A _
    _ ↔ IsQuasiIso f := moduleShiftFunctor_quasiIso_iff f n
    _ ↔ homotopyQuasiIsomorphisms A ((toModuleHomotopy A).map f) :=
      (toModuleHomotopy_mem_quasiIso_iff A f).symm

instance homotopyQuasiIsomorphisms_shift :
    (homotopyQuasiIsomorphisms A).IsCompatibleWithShift ℤ where
  condition n := by
    funext M N f
    exact propext (homotopyShift_quasiIso_iff A f n)

instance homotopyDerivedHasShift : HasShift (HomotopyDerived A) ℤ :=
  inferInstanceAs (HasShift ((homotopyQuasiIsomorphisms A).Localization) ℤ)

instance homotopyToDerived_commShift : (homotopyToDerived A).CommShift ℤ :=
  inferInstanceAs ((homotopyQuasiIsomorphisms A).Q.CommShift ℤ)

instance strictToHomotopyDerived_commShift : (strictToHomotopyDerived A).CommShift ℤ :=
  inferInstanceAs ((toModuleHomotopy A ⋙ homotopyToDerived A).CommShift ℤ)

instance quasiIsomorphisms_shift : (quasiIsomorphisms A).IsCompatibleWithShift ℤ where
  condition n := by
    funext M N f
    exact propext (moduleShiftFunctor_quasiIso_iff f n)

instance derivedHasShift : HasShift (Derived A) ℤ :=
  inferInstanceAs (HasShift ((quasiIsomorphisms A).Localization) ℤ)

instance toDerived_commShift : (toDerived A).CommShift ℤ :=
  inferInstanceAs ((quasiIsomorphisms A).Q.CommShift ℤ)

end DGAlgebra
