import DGAlgebra.ModuleBiprod
import DGAlgebra.ModuleZero
import DGAlgebra.ModuleShiftDerived
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-! Finite biproducts and linear shifts on the actual DG module homotopy category. -/

universe u

open CategoryTheory Limits

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R}

instance leftModuleHasFiniteBiproducts : HasFiniteBiproducts (LeftModule A) := by
  letI : HasFiniteProducts (LeftModule A) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

def homotopyModuleBiprodBicone (M N : LeftModule A) :
    BinaryBicone ((toModuleHomotopy A).obj M) ((toModuleHomotopy A).obj N) where
  pt := (toModuleHomotopy A).obj (moduleBiprod M N)
  fst := (toModuleHomotopy A).map (moduleBiprodFst M N)
  snd := (toModuleHomotopy A).map (moduleBiprodSnd M N)
  inl := (toModuleHomotopy A).map (moduleBiprodInl M N)
  inr := (toModuleHomotopy A).map (moduleBiprodInr M N)
  inl_fst := by rw [← Functor.map_comp, moduleBiprodInl_fst, CategoryTheory.Functor.map_id]
  inl_snd := by rw [← Functor.map_comp, moduleBiprodInl_snd, Functor.map_zero]
  inr_fst := by rw [← Functor.map_comp, moduleBiprodInr_fst, Functor.map_zero]
  inr_snd := by rw [← Functor.map_comp, moduleBiprodInr_snd, CategoryTheory.Functor.map_id]

def homotopyModuleBiprodIsBilimit (M N : LeftModule A) :
    (homotopyModuleBiprodBicone M N).IsBilimit := by
  apply isBinaryBilimitOfTotal
  change (toModuleHomotopy A).map (moduleBiprodFst M N) ≫
      (toModuleHomotopy A).map (moduleBiprodInl M N) +
    (toModuleHomotopy A).map (moduleBiprodSnd M N) ≫
      (toModuleHomotopy A).map (moduleBiprodInr M N) = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
    moduleBiprod_total, CategoryTheory.Functor.map_id]
  rfl

instance moduleHomotopyHasBinaryBiproducts : HasBinaryBiproducts (ModuleHomotopyCategory A) where
  has_binary_biproduct X Y := by
    rcases X with ⟨M⟩
    rcases Y with ⟨N⟩
    exact HasBinaryBiproduct.mk ⟨homotopyModuleBiprodBicone M N, homotopyModuleBiprodIsBilimit M N⟩

instance moduleHomotopyHasFiniteBiproducts : HasFiniteBiproducts (ModuleHomotopyCategory A) := by
  letI : HasFiniteProducts (ModuleHomotopyCategory A) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

instance homotopyShift_linear (n : ℤ) :
    (shiftFunctor (ModuleHomotopyCategory A) n).Linear R := by
  letI : (toModuleHomotopy A ⋙ shiftFunctor (ModuleHomotopyCategory A) n).Linear R :=
    Functor.linear_of_iso R ((toModuleHomotopy A).commShiftIso n)
  constructor
  rintro ⟨M⟩ ⟨N⟩ f r
  obtain ⟨f, rfl⟩ := (toModuleHomotopy A).map_surjective f
  rw [← Functor.map_smul]
  exact (toModuleHomotopy A ⋙ shiftFunctor (ModuleHomotopyCategory A) n).map_smul r f

end DGAlgebra
