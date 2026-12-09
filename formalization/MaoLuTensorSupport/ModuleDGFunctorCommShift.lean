import MaoLuTensorSupport.ModuleDGFunctorShift
import Mathlib.CategoryTheory.Shift.CommShift

universe u
set_option maxHeartbeats 1500000
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

theorem shiftHom_naturality {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    F.toFunctor.map (f⟦n⟧') ≫ F.shiftHom N n =
      F.shiftHom M n ≫ (F.toFunctor.map f)⟦n⟧' := by
  have hs := congrArg (F.mapCochain (shiftModule M n) N n) (moduleTranslationInv_naturality f n)
  simp only [F.map_comp, F.map_ofHom] at hs
  apply HomologicalComplex.Hom.ext
  funext p
  have hv := Cochain.congr_v hs p (p + n) rfl
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v,
    Cochain.ofHom_v, Cochain.ofHom_v] at hv
  change (F.toFunctor.map (f⟦n⟧')).f p ≫ (F.shiftHom N n).f p =
    (F.shiftHom M n).f p ≫ (F.toFunctor.map f).f (p + n)
  rw [F.shiftHom_f, F.shiftHom_f]
  exact hv

def shiftNatIso (n : ℤ) : CategoryTheory.shiftFunctor (LeftModule A) n ⋙ F.toFunctor ≅
    F.toFunctor ⋙ CategoryTheory.shiftFunctor (Complex.{u, u} R) n :=
  NatIso.ofComponents (fun M => F.shiftIso M n) (fun {_ _} f => F.shiftHom_naturality f n)

theorem shiftNatIso_zero : F.shiftNatIso 0 = Functor.CommShift.isoZero F.toFunctor ℤ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply HomologicalComplex.Hom.ext
  funext p
  change (F.shiftHom M 0).f p =
    (F.toFunctor.map (moduleShiftZeroIso M).hom).f p ≫
      ((shiftFunctorZero (Complex.{u, u} R) ℤ).inv.app (F.toFunctor.obj M)).f p
  rw [F.shiftHom_f, moduleTranslationInv_zero]
  change (F.mapCochain _ _ 0 (strictMapToModuleCocycle (moduleShiftZeroIso M).hom).val).v
    p (p + 0) rfl = _
  rw [F.map_ofHom, CochainComplex.shiftFunctorZero_inv_app_f]
  simp only [Cochain.ofHom, Cochain.ofHoms, Cochain.mk_v, HomologicalComplex.XIsoOfEq]
  rfl

theorem shiftNatIso_add (a b : ℤ) :
    F.shiftNatIso (a + b) = Functor.CommShift.isoAdd (F.shiftNatIso a) (F.shiftNatIso b) := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply HomologicalComplex.Hom.ext
  funext p
  change (F.shiftHom M (a + b)).f p =
    (F.toFunctor.map (moduleShiftAddIso M a b).hom).f p ≫
      (F.shiftHom (shiftModule M a) b).f p ≫ (F.shiftHom M a).f (p + b) ≫
        ((shiftFunctorAdd (Complex.{u, u} R) a b).inv.app (F.toFunctor.obj M)).f p
  rw [F.shiftHom_f, F.shiftHom_f, F.shiftHom_f,
    CochainComplex.shiftFunctorAdd_inv_app_f, Cochain.v_comp_XIsoOfEq_hom]
  have hs := congrArg (F.mapCochain (shiftModule M (a + b)) M (a + b))
    (moduleTranslationInv_add M a b)
  simp only [F.map_comp, F.map_ofHom] at hs
  have hv := Cochain.congr_v hs p (p + (a + b)) rfl
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.comp_v _ _ (show b + a = a + b by omega) p (p + b) (p + (a + b)) rfl (by omega)] at hv
  exact hv

def commShift : F.toFunctor.CommShift ℤ where
  iso := F.shiftNatIso
  zero := F.shiftNatIso_zero
  add := F.shiftNatIso_add

end DGAlgebra.ModuleDGFunctor
