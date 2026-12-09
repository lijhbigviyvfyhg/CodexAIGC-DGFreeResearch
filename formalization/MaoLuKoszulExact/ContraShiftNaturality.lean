import MaoLuKoszulExact.ReuseContraShift
import MaoLuKoszulExact.ReuseContraTranslationCoherence
import MaoLuKoszulExact.ReuseOppositeForward
import MaoLuKoszulExact.NativeModuleShiftMap
import MaoLuKoszulExact.NativeModuleShiftAddInverse
import MaoLuKoszulExact.OppositeModuleShiftObjects

open DGAlgebra

/-! Coherent integer translations of a genuine contravariant DG module-valued functor. -/

universe u
set_option maxHeartbeats 1200000
open CategoryTheory HomologicalComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

theorem shiftHom_naturality {M N : LeftModule A} (f : M ⟶ N) (a b : ℤ) (h : a + b = 0) :
    F.toFunctor.map (f⟦a⟧').op ≫ F.shiftHom M a b h =
      F.shiftHom N a b h ≫ (F.toFunctor.map f.op)⟦b⟧' := by
  have hc := congrArg Subtype.val (F.translation_naturality f a)
  change (Cochain.ofHom (F.toFunctor.map (f⟦a⟧').op).hom).comp (F.translation M a).val (zero_add (-a)) =
    (F.translation N a).val.comp (Cochain.ofHom (F.toFunctor.map f.op).hom) (add_zero (-a)) at hc
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  have hv := Cochain.congr_v hc p (p + b) (by omega)
  rw [Cochain.zero_cochain_comp_v, Cochain.comp_zero_cochain_v, Cochain.ofHom_v, Cochain.ofHom_v] at hv
  simp only [Mod_.comp_hom', HomologicalComplex.comp_f]
  rw [nativeModuleShift_map_f]
  change (F.toFunctor.map (f⟦a⟧').op).hom.f p ≫ (F.shiftHom M a b h).hom.f p =
    (F.shiftHom N a b h).hom.f p ≫ (F.toFunctor.map f.op).hom.f (p + b)
  rw [F.shiftHom_f, F.shiftHom_f]
  exact hv

def shiftNatIso (n : ℤ) : shiftFunctor (LeftModule A)ᵒᵖ n ⋙ F.toFunctor ≅
    F.toFunctor ⋙ shiftFunctor (LeftModule B) n :=
  NatIso.ofComponents (fun M => F.shiftIso M.unop (-n) n (neg_add_cancel n))
    (fun {_ _} f => F.shiftHom_naturality f.unop (-n) n (neg_add_cancel n))

theorem shiftNatIso_hom_app (n : ℤ) (M : (LeftModule A)ᵒᵖ) :
    (F.shiftNatIso n).hom.app M = F.shiftHom M.unop (-n) n (neg_add_cancel n) := rfl

theorem shiftNatIso_zero : F.shiftNatIso 0 = Functor.CommShift.isoZero F.toFunctor ℤ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  rw [Functor.CommShift.isoZero_hom_app, shiftFunctorZero_op_hom_app_direct]
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  change (F.shiftHom M.unop 0 0 (by decide)).hom.f p =
    (F.toFunctor.map (moduleShiftZeroIso M.unop).inv.op).hom.f p ≫
      (moduleShiftZeroIso (F.toFunctor.obj M)).inv.hom.f p
  rw [F.shiftHom_f, F.translation_zero]
  rw [moduleShiftZeroIso_inv_hom, CochainComplex.shiftFunctorZero_inv_app_f]
  simp only [strictMapToModuleCocycle, Cochain.ofHom, Cochain.ofHoms, Cochain.mk_v,
    HomologicalComplex.XIsoOfEq]
  rfl

end MaoLuKoszulExact.ModuleDGContravariantToModule
