import MaoLuKoszulExact.ReuseContraConeIdentities

open DGAlgebra

/-! Actual module maps between the image of a cone and the cone of a contravariant image. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

def coneHomInl {M N : LeftModule A} (f : M ⟶ N) :
    aLinearCochains (F.toFunctor.obj (Opposite.op N))
      (shiftModule (F.toFunctor.obj (Opposite.op (moduleCone f))) 1) (-1) :=
  moduleCochainComp (F.map (moduleConeSndCochain f))
    (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1) (zero_add (-1))

def coneHomInrCochain {M N : LeftModule A} (f : M ⟶ N) :
    aLinearCochains (F.toFunctor.obj (Opposite.op M))
      (shiftModule (F.toFunctor.obj (Opposite.op (moduleCone f))) 1) 0 :=
  moduleCochainComp (F.map (moduleConeFstCochain f))
    (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1) (add_neg_cancel 1)

theorem coneHomInr_closed {M N : LeftModule A} (f : M ⟶ N) :
    δ 0 1 (F.coneHomInrCochain f).val = 0 := by
  have hf := congrArg Subtype.val (F.coneFst_closed f)
  change δ 1 2 (F.map (moduleConeFstCochain f)).val = 0 at hf
  have ht := congrArg Subtype.val (moduleTranslation_closed (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)
  change δ (-1) 0 (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val = 0 at ht
  change δ 0 1 ((F.map (moduleConeFstCochain f)).val.comp
    (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (add_neg_cancel 1)) = 0
  rw [δ_comp _ _ (add_neg_cancel 1) 2 0 1 (by decide) (by decide) (by decide), hf, ht]
  simp only [Cochain.comp_zero, Cochain.zero_comp, smul_zero, add_zero]

def coneHomInr {M N : LeftModule A} (f : M ⟶ N) :
    F.toFunctor.obj (Opposite.op M) ⟶ shiftModule (F.toFunctor.obj (Opposite.op (moduleCone f))) 1 :=
  strictMapOfALinearCochain (F.coneHomInrCochain f) (F.coneHomInr_closed f)

theorem coneHomInl_differential {M N : LeftModule A} (f : M ⟶ N) :
    δ (-1) 0 (F.coneHomInl f).val =
      Cochain.ofHom (F.toFunctor.map f.op ≫ F.coneHomInr f).hom := by
  have hs := congrArg Subtype.val (F.coneSnd_differential f)
  change δ 0 1 (F.map (moduleConeSndCochain f)).val +
    (Cochain.ofHom (F.toFunctor.map f.op).hom).comp (F.map (moduleConeFstCochain f)).val (zero_add 1) = 0 at hs
  have hs' := (eq_neg_iff_add_eq_zero).2 hs
  have ht := congrArg Subtype.val (moduleTranslation_closed (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)
  change δ (-1) 0 (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val = 0 at ht
  change δ (-1) 0 ((F.map (moduleConeSndCochain f)).val.comp
    (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (zero_add (-1))) = _
  rw [δ_comp _ _ (zero_add (-1)) 1 0 0 (by decide) (by decide) (by decide), hs', ht]
  simp only [Cochain.comp_zero, zero_add, Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul, Cochain.neg_comp, neg_neg]
  rw [Mod_.comp_hom', Cochain.ofHom_comp]
  change _ = (Cochain.ofHom (F.toFunctor.map f.op).hom).comp
    (Cochain.ofHom (strictMapOfALinearCochain (F.coneHomInrCochain f) (F.coneHomInr_closed f)).hom) (zero_add 0)
  rw [strictMapOfALinearCochain_cochain]
  exact Cochain.comp_assoc _ _ _ (zero_add 1) (add_neg_cancel 1) (by decide)

def coneHom {M N : LeftModule A} (f : M ⟶ N) :
    moduleCone (F.toFunctor.map f.op) ⟶ shiftModule (F.toFunctor.obj (Opposite.op (moduleCone f))) 1 :=
  moduleConeDesc (F.toFunctor.map f.op) (F.coneHomInl f) (F.coneHomInr f) (F.coneHomInl_differential f)

def coneInvFst {M N : LeftModule A} (f : M ⟶ N) :
    aLinearCochains (shiftModule (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)
      (F.toFunctor.obj (Opposite.op N)) 1 :=
  moduleCochainComp (moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)
    (strictMapToModuleCocycle (F.toFunctor.map (moduleConeInr f).op)).val (add_zero 1)

def coneInvSnd {M N : LeftModule A} (f : M ⟶ N) :
    aLinearCochains (shiftModule (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)
      (F.toFunctor.obj (Opposite.op M)) 0 :=
  -moduleCochainComp (moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)
    (F.map (moduleConeInlCochain f)) (add_neg_cancel 1)

theorem coneInvFst_closed {M N : LeftModule A} (f : M ⟶ N) :
    δ 1 2 (F.coneInvFst f).val = 0 := by
  have ht := congrArg Subtype.val (moduleTranslationInv_closed (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)
  change δ 1 2 (moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val = 0 at ht
  change δ 1 2 ((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
    (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (add_zero 1)) = 0
  rw [δ_comp_ofHom, ht, Cochain.zero_comp]

theorem coneInvSnd_differential {M N : LeftModule A} (f : M ⟶ N) :
    δ 0 1 (F.coneInvSnd f).val +
      (F.coneInvFst f).val.comp (Cochain.ofHom (F.toFunctor.map f.op).hom) (add_zero 1) = 0 := by
  have ht := congrArg Subtype.val (moduleTranslationInv_closed (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)
  change δ 1 2 (moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val = 0 at ht
  have hi := congrArg Subtype.val (F.coneInl_differential f)
  change δ (-1) 0 (F.map (moduleConeInlCochain f)).val =
    Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op ≫ F.toFunctor.map f.op).hom at hi
  change δ 0 1 (-((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
      (F.map (moduleConeInlCochain f)).val (add_neg_cancel 1))) +
    ((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
      (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (add_zero 1)).comp
      (Cochain.ofHom (F.toFunctor.map f.op).hom) (add_zero 1) = 0
  rw [δ_neg, δ_comp _ _ (add_neg_cancel 1) 2 0 1 (by decide) (by decide) (by decide), ht, hi]
  simp only [Cochain.zero_comp, smul_zero, add_zero]
  rw [Mod_.comp_hom', Cochain.ofHom_comp, Cochain.comp_assoc _ _ _ (add_zero 1) (zero_add 0) (by decide)]
  exact neg_add_cancel _

def coneInv {M N : LeftModule A} (f : M ⟶ N) :
    shiftModule (F.toFunctor.obj (Opposite.op (moduleCone f))) 1 ⟶ moduleCone (F.toFunctor.map f.op) :=
  moduleConeLift (F.toFunctor.map f.op) (F.coneInvFst f) (F.coneInvFst_closed f)
    (F.coneInvSnd f) (F.coneInvSnd_differential f)

end MaoLuKoszulExact.ModuleDGContravariantToModule
