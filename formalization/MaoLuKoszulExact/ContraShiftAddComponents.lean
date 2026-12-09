import MaoLuKoszulExact.ContraShiftAddValues

open DGAlgebra
universe u
set_option maxHeartbeats 1200000
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

theorem shiftHom_add_component (M : LeftModule A) (a b p : ℤ) (h : -a + -b = -(a+b)) :
    (F.shiftHom M (-(a+b)) (a+b) (neg_add_cancel (a+b))).hom.f p =
      (F.toFunctor.map ((shiftFunctorAdd' (LeftModule A) (-a) (-b) (-(a+b))
        h).inv.app M).op).hom.f p ≫
      (F.shiftHom (shiftModule M (-a)) (-b) b (neg_add_cancel b)).hom.f p ≫
      (F.shiftHom M (-a) a (neg_add_cancel a)).hom.f (p+b) ≫
      ((shiftFunctorAdd (LeftModule B) a b).inv.app (F.toFunctor.obj (Opposite.op M))).hom.f p := by
  rw [F.shiftHom_f, F.shiftHom_f, F.shiftHom_f, nativeModuleShiftAdd_inv_hom,
    CochainComplex.shiftFunctorAdd_inv_app_f, Cochain.v_comp_XIsoOfEq_hom]
  have hv := F.translation_add_component M a b p h
  simp only [nativeModuleShift_obj, nativeModuleDoubleShift_obj, Functor.comp_obj] at hv ⊢
  exact hv

end MaoLuKoszulExact.ModuleDGContravariantToModule
