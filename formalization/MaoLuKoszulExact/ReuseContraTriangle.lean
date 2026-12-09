import MaoLuKoszulExact.ReuseContraConeIso
import MaoLuKoszulExact.ReuseContraHomotopyShift
import MaoLuKoszulExact.ReuseOppositeConnecting
import MaoLuKoszulExact.SignIsoComponents

open DGAlgebra

/-! Contravariant DG functors preserve the actual positive-projection cone convention. -/

universe u
set_option maxHeartbeats 500000
open CategoryTheory HomologicalComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open CochainComplex CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact
variable {R : Type u} [CommRing R]

theorem moduleOppositeConnecting_translation {A : Algebra R} {M N : LeftModule A} (f : M ⟶ N) :
    moduleCochainComp (moduleTranslation (moduleCone f) (-1))
      (strictMapToModuleCocycle (moduleOppositeConnecting f)).val (add_zero 1) = moduleConeFstCochain f := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  change ((moduleTranslation (moduleCone f) (-1)).val.comp
    (Cochain.ofHom (moduleOppositeConnecting f).hom) (add_zero 1)).v p q hpq = _
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, moduleTranslation_v,
    moduleOppositeConnecting_hom_f, cochain_XIsoOfEq_hom_comp_v]
  rfl

namespace ModuleDGContravariantToModule
variable {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

theorem shiftHom_cochain (M : LeftModule A) (a b : ℤ) (h : a + b = 0) :
    Cochain.ofHom (F.shiftHom M a b h).hom =
      (F.translation M a).val.comp (moduleTranslation (F.toFunctor.obj (Opposite.op M)) b).val (by omega) := by
  apply Cochain.ext₀
  intro p
  rw [Cochain.ofHom_v, F.shiftHom_f,
    Cochain.comp_v _ _ (show -a + -b = 0 by omega) p (p + b) p (by omega) (by omega), moduleTranslation_v]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id]

theorem translation_neg_one (M : LeftModule A) :
    F.translation M (-1) = F.map (moduleTranslation M (-1)) := by
  unfold translation
  norm_num

theorem coneHomInr_connecting {M N : LeftModule A} (f : M ⟶ N) :
    F.coneHomInr f = F.toFunctor.map (moduleOppositeConnecting f).op ≫
      F.shiftHom (moduleCone f) (-1) 1 (by decide) := by
  have hs := congrArg (F.mapCochain (moduleCone f) M 1) (moduleOppositeConnecting_translation f)
  simp only [F.map_comp, F.map_ofHom, mul_zero, Int.negOnePow_zero, one_smul] at hs
  have hv := congrArg Subtype.val hs
  change (Cochain.ofHom (F.toFunctor.map (moduleOppositeConnecting f).op).hom).comp
    (F.map (moduleTranslation (moduleCone f) (-1))).val (zero_add 1) =
    (F.map (moduleConeFstCochain f)).val at hv
  apply Mod_.hom_ext
  apply Cochain.ofHom_injective
  rw [Mod_.comp_hom', Cochain.ofHom_comp, F.shiftHom_cochain, F.translation_neg_one]
  change Cochain.ofHom (strictMapOfALinearCochain (F.coneHomInrCochain f) (F.coneHomInr_closed f)).hom = _
  rw [strictMapOfALinearCochain_cochain]
  change (F.map (moduleConeFstCochain f)).val.comp
      (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (add_neg_cancel 1) =
    (Cochain.ofHom (F.toFunctor.map (moduleOppositeConnecting f).op).hom).comp
      ((F.map (moduleTranslation (moduleCone f) (-1))).val.comp
        (moduleTranslation (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val (add_neg_cancel 1)) (zero_add 0)
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, hv]

theorem coneHom_proj {M N : LeftModule A} (f : M ⟶ N) :
    F.coneHom f ≫ (F.toFunctor.map (moduleConeInr f).op)⟦(1 : ℤ)⟧' =
      moduleConeProj (F.toFunctor.map f.op) := by
  have hc := F.coneHom_fst f
  apply Mod_.hom_ext
  apply HomologicalComplex.Hom.ext
  funext p
  have hv := Cochain.congr_v hc p (p + 1) rfl
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v] at hv
  change (F.coneHom f).hom.f p ≫
      ((moduleTranslationInv (F.toFunctor.obj (Opposite.op (moduleCone f))) 1).val.comp
        (Cochain.ofHom (F.toFunctor.map (moduleConeInr f).op).hom) (add_zero 1)).v p (p + 1) rfl = _ at hv
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v, moduleTranslationInv_v] at hv
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom] at hv
  simp only [Mod_.comp_hom', HomologicalComplex.comp_f]
  erw [moduleShiftFunctor_map_hom (F.toFunctor.map (moduleConeInr f).op) 1]
  change (F.coneHom f).hom.f p ≫ (F.toFunctor.map (moduleConeInr f).op).hom.f (p + 1) =
    (coneProjectionUnderlying (F.toFunctor.map f.op)).f p
  change _ = ((mappingCone.fst (F.toFunctor.map f.op).hom).val.rightShift 1 0 (zero_add 1)).v p p (add_zero p)
  rw [cochain_rightShift_v']
  exact hv

theorem triangulatedCommShiftIso_one_hom (M : LeftModule A) :
    letI := F.triangulatedCommShift
    ((F.toFunctor.commShiftIso (1 : ℤ)).hom.app (Opposite.op M)) =
      -F.shiftHom M (-1) 1 (by decide) := by
  letI := F.triangulatedCommShift
  change (signIso 1 (F.shiftNatIso 1)).hom.app (Opposite.op M) = _
  simp only [signIso, Int.negOnePow_one, Units.neg_smul, one_smul]
  rfl

theorem standardTriangle_second {M N : LeftModule A} (f : M ⟶ N) :
    moduleConeInr (F.toFunctor.map f.op) ≫ (signIso 1 (F.coneIso f)).hom =
      F.toFunctor.map (moduleOppositeConnecting f).op ≫
        (-F.shiftHom (moduleCone f) (-1) 1 (by decide)) := by
  rw [signIso_one_hom]
  simp only [Preadditive.comp_neg]
  apply congrArg Neg.neg
  exact (moduleConeInr_desc _ _ _ _).trans (F.coneHomInr_connecting f)

theorem standardTriangle_third {M N : LeftModule A} (f : M ⟶ N) :
    (signIso 1 (F.coneIso f)).hom ≫
        (-((F.toFunctor.map (moduleConeInr f).op)⟦(1 : ℤ)⟧')) =
      moduleConeProj (F.toFunctor.map f.op) := by
  rw [signIso_one_hom, Preadditive.neg_comp_neg]
  exact F.coneHom_proj f

def standardTriangleIso {M N : LeftModule A} (f : M ⟶ N) :
    letI := F.triangulatedCommShift
    moduleStandardTriangle (F.toFunctor.map f.op) ≅
      (F.toFunctor.mapTriangle.obj ((triangleOpEquivalence (LeftModule A)).functor.obj
        (Opposite.op (moduleStandardTriangle f)))).rotate := by
  letI := F.triangulatedCommShift
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (signIso 1 (F.coneIso f)) ?_ ?_ ?_
  · change F.toFunctor.map f.op ≫ 𝟙 _ = 𝟙 _ ≫ F.toFunctor.map f.op
    rw [Category.id_comp, Category.comp_id]
  · change moduleConeInr (F.toFunctor.map f.op) ≫ (signIso 1 (F.coneIso f)).hom =
      𝟙 _ ≫ (F.toFunctor.map (moduleOppositeConnecting f).op ≫
        (F.toFunctor.commShiftIso (1 : ℤ)).hom.app (Opposite.op (moduleCone f)))
    rw [Category.id_comp, F.triangulatedCommShiftIso_one_hom]
    exact F.standardTriangle_second f
  · change moduleConeProj (F.toFunctor.map f.op) ≫ (CategoryTheory.shiftFunctor (LeftModule B) (1 : ℤ)).map (𝟙 _) =
      (signIso 1 (F.coneIso f)).hom ≫ (-((F.toFunctor.map (moduleConeInr f).op)⟦(1 : ℤ)⟧'))
    rw [CategoryTheory.Functor.map_id]
    simp only [nativeModuleShift_obj]
    rw [Category.comp_id]
    exact (F.standardTriangle_third f).symm

end ModuleDGContravariantToModule
end MaoLuKoszulExact
