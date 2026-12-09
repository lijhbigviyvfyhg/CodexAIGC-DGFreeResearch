import MaoLuKoszulExact.ContraShiftAddComponents
import MaoLuKoszulExact.OppositeShiftAddWitness

open DGAlgebra

universe u
set_option maxHeartbeats 5000000
open CategoryTheory HomologicalComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

theorem shiftNatIso_add (a b : ℤ) :
    F.shiftNatIso (a + b) = Functor.CommShift.isoAdd (F := F.toFunctor) (F.shiftNatIso a) (F.shiftNatIso b) := by
  let h : -a + -b = -(a+b) := by omega
  apply Iso.ext
  apply NatTrans.ext
  funext M
  rw [Functor.CommShift.isoAdd_hom_app (F.shiftNatIso a) (F.shiftNatIso b) M,
    shiftFunctorAdd_op_hom_app_of_eq (C := LeftModule A) a b M h]
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  simp only [Mod_.comp_hom', HomologicalComplex.comp_f]
  rw [nativeModuleShift_map_f]
  simp only [F.shiftNatIso_hom_app]
  simp only [nativeOppositeModuleShift_obj M a]
  exact F.shiftHom_add_component M.unop a b p h

def commShift : F.toFunctor.CommShift ℤ where
  iso := F.shiftNatIso
  zero := F.shiftNatIso_zero
  add := F.shiftNatIso_add

end MaoLuKoszulExact.ModuleDGContravariantToModule
