import MaoLuTensorSupport.RelativeTensorQuasiIso
import MaoLuTensorSupport.ModuleLTensorComparison
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

universe u v
open CategoryTheory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
variable [HasDerivedCategory.{v} (ModuleCat.{u} R)]

theorem derivedRelativeTensorCounit_isIso_of_left_flat
    (M : ModuleHomotopyCategory (oppositeAlgebra A)) (N : ModuleHomotopyCategory A)
    (hN : homotopyKFlat A N) :
    IsIso ((derivedRelativeTensorCounit A).app (M, N)) := by
  let M' := (projectiveDerivedSection (oppositeAlgebra A)).obj
    ((homotopyToDerived (oppositeAlgebra A)).obj M)
  let N' := (projectiveDerivedSection A).obj ((homotopyToDerived A).obj N)
  let a := (projectiveDerivedSectionAdjunction (oppositeAlgebra A)).counit.app M
  let b := (projectiveDerivedSectionAdjunction A).counit.app N
  have hM' : IsRightKFlat ((rightModuleOppositeEquivalence A).inverse.obj M'.as) :=
    isRightKFlat_inverse_of_projective M'.as ((isKProjective_iff M'.as).2
      (projectiveDerivedSection_projective (oppositeAlgebra A) _))
  rw [derivedRelativeTensorCounit_app]
  apply (DerivedCategory.isIso_Qh_map_iff _).2
  change HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)
    (((relativeTensorHomotopyFunctor A).map a).app N' ≫
      ((relativeTensorHomotopyFunctor A).obj M).map b)
  erw [← ((relativeTensorHomotopyFunctor A).map a).naturality b]
  letI : (HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).IsStableUnderComposition := by
    rw [HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
    infer_instance
  exact (HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).comp_mem _ _
    (relativeTensorHomotopyCovariant_quasiIso _ hM' b (projectiveDerivedSectionCounit_quasiIso A N))
    (relativeTensorHomotopyFlip_quasiIso N hN a
      (projectiveDerivedSectionCounit_quasiIso (oppositeAlgebra A) M))

theorem derivedRelativeTensorCounit_isIso_of_right_flat
    (M : ModuleHomotopyCategory (oppositeAlgebra A)) (N : ModuleHomotopyCategory A)
    (hM : IsRightKFlat ((rightModuleOppositeEquivalence A).inverse.obj M.as)) :
    IsIso ((derivedRelativeTensorCounit A).app (M, N)) := by
  let N' := (projectiveDerivedSection A).obj ((homotopyToDerived A).obj N)
  let a := (projectiveDerivedSectionAdjunction (oppositeAlgebra A)).counit.app M
  let b := (projectiveDerivedSectionAdjunction A).counit.app N
  have hN' : homotopyKFlat A N' := (isKFlat_iff N'.as).1
    (isKProjective_isKFlat N'.as ((isKProjective_iff N'.as).2
      (projectiveDerivedSection_projective A _)))
  rw [derivedRelativeTensorCounit_app]
  apply (DerivedCategory.isIso_Qh_map_iff _).2
  change HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)
    (((relativeTensorHomotopyFunctor A).map a).app N' ≫
      ((relativeTensorHomotopyFunctor A).obj M).map b)
  letI : (HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).IsStableUnderComposition := by
    rw [HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
    infer_instance
  exact (HomotopyCategory.quasiIso (ModuleCat R) (ComplexShape.up ℤ)).comp_mem _ _
    (relativeTensorHomotopyFlip_quasiIso N' hN' a
      (projectiveDerivedSectionCounit_quasiIso (oppositeAlgebra A) M))
    (relativeTensorHomotopyCovariant_quasiIso _ hM b (projectiveDerivedSectionCounit_quasiIso A N))

def LTensorLeftFlatIso
    (M : ModuleHomotopyCategory (oppositeAlgebra A)) (N : ModuleHomotopyCategory A)
    (hN : homotopyKFlat A N) :
    ((LTensor A).obj ((homotopyToDerived (oppositeAlgebra A)).obj M)).obj
      ((homotopyToDerived A).obj N) ≅ (relativeTensorToDerived A).obj (M, N) := by
  letI := derivedRelativeTensorCounit_isIso_of_left_flat A M N hN
  exact asIso ((derivedRelativeTensorCounit A).app (M, N))

def LTensorRightFlatIso
    (M : ModuleHomotopyCategory (oppositeAlgebra A)) (N : ModuleHomotopyCategory A)
    (hM : IsRightKFlat ((rightModuleOppositeEquivalence A).inverse.obj M.as)) :
    ((LTensor A).obj ((homotopyToDerived (oppositeAlgebra A)).obj M)).obj
      ((homotopyToDerived A).obj N) ≅ (relativeTensorToDerived A).obj (M, N) := by
  letI := derivedRelativeTensorCounit_isIso_of_right_flat A M N hM
  exact asIso ((derivedRelativeTensorCounit A).app (M, N))

end DGAlgebra

