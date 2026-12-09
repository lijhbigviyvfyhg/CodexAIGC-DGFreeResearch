import MaoLuKoszulExact.ReuseContraTranslation

open DGAlgebra

/-! Actual module isomorphisms reversing translations under a contravariant DG functor. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

def shiftHom (M : LeftModule A) (a b : ℤ) (h : a + b = 0) :
    F.toFunctor.obj (Opposite.op (shiftModule M a)) ⟶ shiftModule (F.toFunctor.obj (Opposite.op M)) b := by
  let z : Cocycle (F.toFunctor.obj (Opposite.op (shiftModule M a))).X
      (F.toFunctor.obj (Opposite.op M)).X (-a) := Cocycle.mk (F.translation M a).val (-a + 1) rfl
    (congrArg Subtype.val (F.translation_closed M a))
  let g : (F.toFunctor.obj (Opposite.op (shiftModule M a))).X ⟶
      (shiftModule (F.toFunctor.obj (Opposite.op M)) b).X := Cocycle.homOf (z.rightShift b 0 (by omega))
  have hg : IsALinear (M := F.toFunctor.obj (Opposite.op (shiftModule M a)))
      (N := shiftModule (F.toFunctor.obj (Opposite.op M)) b) (Cochain.ofHom g) := by
    dsimp only [g]
    rw [Cocycle.cochain_ofHom_homOf_eq_coe]
    exact (isALinear_rightShift_iff (M := F.toFunctor.obj (Opposite.op (shiftModule M a)))
      (N := F.toFunctor.obj (Opposite.op M)) (F.translation M a).val b 0 (by omega)).2
      (F.translation M a).property
  exact Mod_.Hom.mk' g ((isALinear_ofHom_iff
    (M := F.toFunctor.obj (Opposite.op (shiftModule M a)))
    (N := shiftModule (F.toFunctor.obj (Opposite.op M)) b) g).1 hg).smul_hom

theorem shiftHom_f (M : LeftModule A) (a b : ℤ) (h : a + b = 0) (p : ℤ) :
    (F.shiftHom M a b h).hom.f p = (F.translation M a).val.v p (p + b) (by omega) := by
  change ((F.translation M a).val.rightShift b 0 (by omega)).v p p (add_zero p) = _
  rw [cochain_rightShift_v']

def shiftComponentIso (M : LeftModule A) (a b : ℤ) (h : a + b = 0) (p : ℤ) :
    (F.toFunctor.obj (Opposite.op (shiftModule M a))).X.X p ≅
      (F.toFunctor.obj (Opposite.op M)).X.X (p + b) where
  hom := (F.translation M a).val.v p (p + b) (by omega)
  inv := (F.translationInv M a).val.v (p + b) p (by omega)
  hom_inv_id := by
    have hc := congrArg Subtype.val (F.translation_comp_inv M a)
    change (F.translation M a).val.comp (F.translationInv M a).val (neg_add_cancel a) =
      Cochain.ofHom (𝟙 (F.toFunctor.obj (Opposite.op (shiftModule M a))).X) at hc
    have hv := Cochain.congr_v hc p p (add_zero p)
    rw [Cochain.comp_v _ _ (neg_add_cancel a) p (p + b) p (by omega) (by omega), Cochain.ofHom_v] at hv
    exact hv
  inv_hom_id := by
    have hc := congrArg Subtype.val (F.translationInv_comp M a)
    change (F.translationInv M a).val.comp (F.translation M a).val (add_neg_cancel a) =
      Cochain.ofHom (𝟙 (F.toFunctor.obj (Opposite.op M)).X) at hc
    have hv := Cochain.congr_v hc (p + b) (p + b) (add_zero (p + b))
    rw [Cochain.comp_v _ _ (add_neg_cancel a) (p + b) p (p + b) (by omega) (by omega),
      Cochain.ofHom_v] at hv
    exact hv

instance shiftHom_isIso (M : LeftModule A) (a b : ℤ) (h : a + b = 0) :
    IsIso (F.shiftHom M a b h) := by
  letI : ∀ p, IsIso ((F.shiftHom M a b h).hom.f p) := by
    intro p
    rw [F.shiftHom_f]
    exact inferInstanceAs (IsIso (F.shiftComponentIso M a b h p).hom)
  letI : IsIso (F.shiftHom M a b h).hom := HomologicalComplex.Hom.isIso_of_components _
  change IsIso (MaoLuKoszulFunctors.moduleIsoOfUnderlying (F.shiftHom M a b h)).hom
  infer_instance

def shiftIso (M : LeftModule A) (a b : ℤ) (h : a + b = 0) :
    F.toFunctor.obj (Opposite.op (shiftModule M a)) ≅ shiftModule (F.toFunctor.obj (Opposite.op M)) b :=
  asIso (F.shiftHom M a b h)

end MaoLuKoszulExact.ModuleDGContravariantToModule
