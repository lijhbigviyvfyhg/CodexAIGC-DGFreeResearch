import MaoLuDGSupport.ModuleInjectiveAdjunction
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

instance injectiveDerivedSection_full : (injectiveDerivedSection A).Full := by
  dsimp [injectiveDerivedSection]
  infer_instance

instance injectiveDerivedSection_faithful : (injectiveDerivedSection A).Faithful := by
  dsimp [injectiveDerivedSection]
  infer_instance

theorem injectiveDerivedSectionUnit_quasiIso (M : ModuleHomotopyCategory A) :
    homotopyQuasiIsomorphisms A ((injectiveDerivedSectionAdjunction A).unit.app M) := by
  apply (homotopyToDerived_map_isIso_iff A _).1
  let adj := injectiveDerivedSectionAdjunction A
  haveI : IsIso (adj.counit.app ((homotopyToDerived A).obj M)) := inferInstance
  have heq : (homotopyToDerived A).map (adj.unit.app M) =
      inv (adj.counit.app ((homotopyToDerived A).obj M)) :=
    (IsIso.inv_eq_of_inv_hom_id (adj.left_triangle_components M)).symm
  rw [heq]
  infer_instance

theorem injectiveDerivedSectionUnit_isIso (M : ModuleHomotopyCategory A)
    (hM : homotopyKInjective A M) : IsIso ((injectiveDerivedSectionAdjunction A).unit.app M) :=
  (homotopyKInjective_quasiIso_iff_isIso A hM
    (injectiveDerivedSection_injective A ((homotopyToDerived A).obj M)) _).1
      (injectiveDerivedSectionUnit_quasiIso A M)

end DGAlgebra
