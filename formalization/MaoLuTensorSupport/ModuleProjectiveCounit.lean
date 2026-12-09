import MaoLuDGSupport.ModuleProjectiveAdjunction
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! The natural K-projective replacement map is a quasi-isomorphism. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

instance projectiveDerivedSection_full : (projectiveDerivedSection A).Full := by
  dsimp [projectiveDerivedSection]
  infer_instance

instance projectiveDerivedSection_faithful : (projectiveDerivedSection A).Faithful := by
  dsimp [projectiveDerivedSection]
  infer_instance

theorem projectiveDerivedSectionCounit_quasiIso (M : ModuleHomotopyCategory A) :
    homotopyQuasiIsomorphisms A ((projectiveDerivedSectionAdjunction A).counit.app M) := by
  apply (homotopyToDerived_map_isIso_iff A _).1
  let adj := projectiveDerivedSectionAdjunction A
  haveI : IsIso (adj.unit.app ((homotopyToDerived A).obj M)) := inferInstance
  have heq : (homotopyToDerived A).map (adj.counit.app M) =
      inv (adj.unit.app ((homotopyToDerived A).obj M)) :=
    (IsIso.inv_eq_of_hom_inv_id (adj.right_triangle_components M)).symm
  rw [heq]
  infer_instance

theorem projectiveDerivedSectionCounit_isIso (M : ModuleHomotopyCategory A)
    (hM : homotopyKProjective A M) :
    IsIso ((projectiveDerivedSectionAdjunction A).counit.app M) :=
  (homotopyKProjective_quasiIso_iff_isIso A
    (projectiveDerivedSection_projective A ((homotopyToDerived A).obj M)) hM _).1
      (projectiveDerivedSectionCounit_quasiIso A M)

end DGAlgebra
