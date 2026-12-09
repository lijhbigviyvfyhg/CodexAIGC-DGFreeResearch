import MaoLuKoszulExact.ContraShiftNaturality

open DGAlgebra
universe u
set_option maxHeartbeats 1200000
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

theorem translation_add_component (M : LeftModule A) (a b p : ℤ) (h : -a + -b = -(a+b)) :
    (F.translation M (-(a+b))).val.v p (p+(a+b)) (by omega) =
      (F.toFunctor.map ((shiftFunctorAdd' (LeftModule A) (-a) (-b) (-(a+b))
        h).inv.app M).op).hom.f p ≫
      (F.translation (shiftModule M (-a)) (-b)).val.v p (p+b) (by omega) ≫
      (F.translation M (-a)).val.v (p+b) (p+(a+b)) (by omega) := by
  have hc := congrArg Subtype.val (F.translation_add' M (-a) (-b) (-(a+b)) h)
  dsimp only [moduleCochainComp, strictMapToModuleCocycle] at hc
  simp only [nativeModuleShift_obj, nativeModuleDoubleShift_obj, Functor.comp_obj] at hc ⊢
  have hv := Cochain.congr_v hc p (p+(a+b)) (by omega)
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.comp_v _ _ (show -(-b) + -(-a) = -(-(a+b)) by omega)
      p (p+b) (p+(a+b)) (by omega) (by omega)] at hv
  simp only [nativeModuleShift_obj, nativeModuleDoubleShift_obj, Functor.comp_obj] at hv ⊢
  exact hv

end MaoLuKoszulExact.ModuleDGContravariantToModule
