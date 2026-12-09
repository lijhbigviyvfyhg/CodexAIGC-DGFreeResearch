import MaoLuKoszulExact.ReuseContraConeMaps
import MaoLuKoszulExact.ReuseCochainTranslationCancellation

open DGAlgebra

/-! A contravariant DG functor sends a module cone to the shifted cone of its image. -/

universe u
set_option maxHeartbeats 500000
open CategoryTheory HomologicalComplex
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

theorem inl_coneHom {M N : LeftModule A} (f : M ⟶ N) :
    (mappingCone.inl (F.toFunctor.map f.op).hom).comp (Cochain.ofHom (F.coneHom f).hom) (add_zero (-1)) =
      (F.coneHomInl f).val := mappingCone.inl_desc _ _ _ (F.coneHomInl_differential f)

theorem inr_coneHom {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (mappingCone.inr (F.toFunctor.map f.op).hom)).comp
      (Cochain.ofHom (F.coneHom f).hom) (zero_add 0) = (F.coneHomInrCochain f).val := by
  rw [← Cochain.ofHom_comp]
  have h := congrArg Cochain.ofHom (mappingCone.inr_desc (F.toFunctor.map f.op).hom
    (F.coneHomInl f).val (F.coneHomInr f).hom (F.coneHomInl_differential f))
  exact h.trans (strictMapOfALinearCochain_cochain _ _)

theorem coneInv_fst {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.coneInv f).hom).comp (mappingCone.fst (F.toFunctor.map f.op).hom).val (zero_add 1) =
      (F.coneInvFst f).val := mappingCone.lift_fst _ _ _ _

theorem coneInv_snd {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.coneInv f).hom).comp (mappingCone.snd (F.toFunctor.map f.op).hom) (zero_add 0) =
      (F.coneInvSnd f).val := mappingCone.lift_snd _ _ _ _

theorem coneHomInl_fst {M N : LeftModule A} (f : M ⟶ N) :
    (F.coneHomInl f).val.comp (F.coneInvFst f).val (neg_add_cancel 1) =
      Cochain.ofHom (𝟙 (F.toFunctor.obj (Opposite.op N)).X) := by
  have hc := congrArg Subtype.val (F.cone_snd_inr f)
  change (F.map (moduleConeSndCochain f)).val.comp
    (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (zero_add 0) = _ at hc
  change ((F.map (moduleConeSndCochain f)).val.comp
      (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (zero_add (-1))).comp
    ((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
      (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (add_zero 1)) (neg_add_cancel 1) = _
  erw [cochain_comp_translation_cancel (F.toFunctor.obj (Opposite.op (moduleCone f)))
    (F.map (moduleConeSndCochain f)).val (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (zero_add 0)]
  exact hc

theorem coneHomInr_fst {M N : LeftModule A} (f : M ⟶ N) :
    (F.coneHomInrCochain f).val.comp (F.coneInvFst f).val (zero_add 1) = 0 := by
  have hc := congrArg Subtype.val (F.cone_fst_inr f)
  change (F.map (moduleConeFstCochain f)).val.comp
    (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (add_zero 1) = 0 at hc
  change ((F.map (moduleConeFstCochain f)).val.comp
      (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (add_neg_cancel 1)).comp
    ((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
      (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (add_zero 1)) (zero_add 1) = _
  erw [cochain_comp_translation_cancel (F.toFunctor.obj (Opposite.op (moduleCone f)))
    (F.map (moduleConeFstCochain f)).val (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (add_zero 1)]
  exact hc

theorem coneHomInl_snd {M N : LeftModule A} (f : M ⟶ N) :
    (F.coneHomInl f).val.comp (F.coneInvSnd f).val (add_zero (-1)) = 0 := by
  have hc := congrArg Subtype.val (F.cone_snd_inl f)
  change (F.map (moduleConeSndCochain f)).val.comp (F.map (moduleConeInlCochain f)).val (zero_add (-1)) = 0 at hc
  change ((F.map (moduleConeSndCochain f)).val.comp
      (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (zero_add (-1))).comp
    (-((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
      (F.map (moduleConeInlCochain f)).val (add_neg_cancel 1))) (add_zero (-1)) = 0
  rw [Cochain.comp_neg]
  erw [cochain_comp_translation_cancel (F.toFunctor.obj (Opposite.op (moduleCone f)))
    (F.map (moduleConeSndCochain f)).val (F.map (moduleConeInlCochain f)).val (zero_add (-1)), hc, neg_zero]

theorem coneHomInr_snd {M N : LeftModule A} (f : M ⟶ N) :
    (F.coneHomInrCochain f).val.comp (F.coneInvSnd f).val (zero_add 0) =
      Cochain.ofHom (𝟙 (F.toFunctor.obj (Opposite.op M)).X) := by
  have hc := congrArg Subtype.val (F.cone_fst_inl f)
  change (F.map (moduleConeFstCochain f)).val.comp (F.map (moduleConeInlCochain f)).val (add_neg_cancel 1) =
    -(Cochain.ofHom (𝟙 (F.toFunctor.obj (Opposite.op M)).X)) at hc
  change ((F.map (moduleConeFstCochain f)).val.comp
      (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (add_neg_cancel 1)).comp
    (-((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
      (F.map (moduleConeInlCochain f)).val (add_neg_cancel 1))) (zero_add 0) = _
  rw [Cochain.comp_neg]
  erw [cochain_comp_translation_cancel (F.toFunctor.obj (Opposite.op (moduleCone f)))
    (F.map (moduleConeFstCochain f)).val (F.map (moduleConeInlCochain f)).val (add_neg_cancel 1), hc, neg_neg]

theorem coneHom_fst {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.coneHom f).hom).comp (F.coneInvFst f).val (zero_add 1) =
      (mappingCone.fst (F.toFunctor.map f.op).hom).val := by
  apply (mappingCone.ext_cochain_from_iff (F.toFunctor.map f.op).hom 0 1 rfl).2
  constructor
  · rw [← Cochain.comp_assoc_of_second_is_zero_cochain, F.inl_coneHom, F.coneHomInl_fst, mappingCone.inl_fst]
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain, F.inr_coneHom, F.coneHomInr_fst, mappingCone.inr_fst]

theorem coneHom_snd {M N : LeftModule A} (f : M ⟶ N) :
    (Cochain.ofHom (F.coneHom f).hom).comp (F.coneInvSnd f).val (zero_add 0) =
      mappingCone.snd (F.toFunctor.map f.op).hom := by
  apply (mappingCone.ext_cochain_from_iff (F.toFunctor.map f.op).hom (-1) 0 (by decide)).2
  constructor
  · rw [← Cochain.comp_assoc_of_second_is_zero_cochain, F.inl_coneHom, F.coneHomInl_snd, mappingCone.inl_snd]
  · rw [← Cochain.comp_assoc_of_first_is_zero_cochain, F.inr_coneHom, F.coneHomInr_snd, mappingCone.inr_snd]

theorem coneHom_inv_id {M N : LeftModule A} (f : M ⟶ N) : F.coneHom f ≫ F.coneInv f = 𝟙 _ := by
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  rw [Mod_.comp_hom', Cochain.ofHom_comp]
  apply (mappingCone.ext_cochain_to_iff (F.toFunctor.map f.op).hom 0 1 rfl).2
  constructor
  · rw [Cochain.comp_assoc_of_first_is_zero_cochain, F.coneInv_fst, F.coneHom_fst]
    erw [Cochain.id_comp]
  · rw [Cochain.comp_assoc_of_first_is_zero_cochain, F.coneInv_snd, F.coneHom_snd]
    erw [Cochain.id_comp]

theorem coneInv_hom_id {M N : LeftModule A} (f : M ⟶ N) : F.coneInv f ≫ F.coneHom f = 𝟙 _ := by
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  rw [Mod_.comp_hom', Cochain.ofHom_comp]
  change (Cochain.ofHom (mappingCone.lift _ _ _ _)).comp _ (add_zero 0) = _
  rw [mappingCone.ofHom_lift]
  simp only [mappingCone.liftCochain, Cochain.add_comp,
    Cochain.comp_assoc_of_third_is_zero_cochain, F.inl_coneHom, F.inr_coneHom]
  change ((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
        (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (add_zero 1)).comp
      ((F.map (moduleConeSndCochain f)).val.comp
        (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (zero_add (-1))) (add_neg_cancel 1) +
    (-((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
        (F.map (moduleConeInlCochain f)).val (add_neg_cancel 1))).comp
      ((F.map (moduleConeFstCochain f)).val.comp
        (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (add_neg_cancel 1)) (zero_add 0) = _
  rw [Cochain.neg_comp]
  erw [cochain_translation_conjugation_comp (F.toFunctor.obj (Opposite.op (moduleCone f)))
    (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (F.map (moduleConeSndCochain f)).val (zero_add 0),
    cochain_translation_conjugation_comp (F.toFunctor.obj (Opposite.op (moduleCone f)))
      (F.map (moduleConeInlCochain f)).val (F.map (moduleConeFstCochain f)).val (neg_add_cancel 1)]
  rw [← Cochain.neg_comp, ← Cochain.comp_neg, ← Cochain.add_comp, ← Cochain.comp_add, add_comm]
  have hi := congrArg Subtype.val (F.cone_identity f)
  change -(F.map (moduleConeInlCochain f)).val.comp (F.map (moduleConeFstCochain f)).val (neg_add_cancel 1) +
    (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom).comp (F.map (moduleConeSndCochain f)).val (zero_add 0) =
    Cochain.ofHom (𝟙 (F.toFunctor.obj (Opposite.op (moduleCone f))).X) at hi
  rw [hi, Cochain.comp_id]
  exact congrArg Subtype.val (moduleTranslationInv_comp (F.toFunctor.obj (Opposite.op (moduleCone f))) 1)

def coneIso {M N : LeftModule A} (f : M ⟶ N) :
    moduleCone (F.toFunctor.map f.op) ≅ shiftModule (F.toFunctor.obj (Opposite.op (moduleCone f))) 1 where
  hom := F.coneHom f
  inv := F.coneInv f
  hom_inv_id := F.coneHom_inv_id f
  inv_hom_id := F.coneInv_hom_id f

end MaoLuKoszulExact.ModuleDGContravariantToModule
