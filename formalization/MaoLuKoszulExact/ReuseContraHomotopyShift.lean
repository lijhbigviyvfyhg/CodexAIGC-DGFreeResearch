import MaoLuKoszulExact.ReuseContraCommShift
import MaoLuKoszulExact.ReuseCommShiftDescent
import MaoLuKoszulExact.ReusePrecompositionOpposite
import MaoLuDGSupport.AdjunctionLinear
import MaoLuDGSupport.SignCommShift
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

open DGAlgebra

/-! Coherent contravariant translations on the genuine module homotopy quotient. -/

universe u
open CategoryTheory CategoryTheory.Functor CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

def triangulatedCommShift : F.toFunctor.CommShift ℤ := by
  letI := F.commShift
  exact signTwistCommShift F.toFunctor

def oppositePrecompositionFull :
    ((Functor.whiskeringLeft (LeftModule A)ᵒᵖ (ModuleHomotopyCategory A)ᵒᵖ (ModuleHomotopyCategory B)).obj
      (toModuleHomotopy A).op).Full := by
  letI : ((Functor.whiskeringLeft (LeftModule A) (ModuleHomotopyCategory A)
      (ModuleHomotopyCategory B)ᵒᵖ).obj (toModuleHomotopy A)).Full :=
    CategoryTheory.Quotient.full_whiskeringLeft_functor _ _
  exact precompositionOppositeFull (toModuleHomotopy A)

def oppositePrecompositionFaithful :
    ((Functor.whiskeringLeft (LeftModule A)ᵒᵖ (ModuleHomotopyCategory A)ᵒᵖ (ModuleHomotopyCategory B)).obj
      (toModuleHomotopy A).op).Faithful := by
  letI : ((Functor.whiskeringLeft (LeftModule A) (ModuleHomotopyCategory A)
      (ModuleHomotopyCategory B)ᵒᵖ).obj (toModuleHomotopy A)).Faithful :=
    CategoryTheory.Quotient.faithful_whiskeringLeft_functor _ _
  exact precompositionOppositeFaithful (toModuleHomotopy A)

instance toHomotopy_commShift : F.toHomotopy.CommShift ℤ := by
  letI := F.triangulatedCommShift
  letI := oppositePrecompositionFull (A := A) (B := B)
  letI := oppositePrecompositionFaithful (A := A) (B := B)
  exact commShiftDescent (toModuleHomotopy A).op (F.toFunctor ⋙ toModuleHomotopy B)
    F.toHomotopy F.toHomotopyFactors ℤ

theorem toHomotopyFactors_commShift :
    letI := F.triangulatedCommShift
    NatTrans.CommShift F.toHomotopyFactors.hom ℤ := by
  letI := F.triangulatedCommShift
  letI := oppositePrecompositionFull (A := A) (B := B)
  letI := oppositePrecompositionFaithful (A := A) (B := B)
  exact commShiftDescent_compatibility (toModuleHomotopy A).op (F.toFunctor ⋙ toModuleHomotopy B)
    F.toHomotopy F.toHomotopyFactors ℤ

instance toHomotopy_additive : F.toHomotopy.Additive := by
  letI : ((toModuleHomotopy A).op ⋙ F.toHomotopy).Additive :=
    Functor.additive_of_iso F.toHomotopyFactors.symm
  exact Functor.additive_of_full_essSurj_comp (toModuleHomotopy A).op F.toHomotopy

instance toHomotopy_linear : F.toHomotopy.Linear R := by
  letI : (toModuleHomotopy A).op.Linear R := by
    constructor
    intro X Y f r
    apply Quiver.Hom.unop_inj
    exact (toModuleHomotopy A).map_smul r f.unop
  letI : ((toModuleHomotopy A).op ⋙ F.toHomotopy).Linear R :=
    Functor.linear_of_iso R F.toHomotopyFactors.symm
  exact functor_linear_of_essSurj_comp R (toModuleHomotopy A).op F.toHomotopy

end MaoLuKoszulExact.ModuleDGContravariantToModule
