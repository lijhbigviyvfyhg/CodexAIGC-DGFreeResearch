import MaoLuKoszulExact.ReuseContraBasic
import MaoLuKoszulExact.ReuseShiftSigns

open DGAlgebra

/-! The quadratic signs turn contravariant images of translations into inverse graded maps. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

def translation (M : LeftModule A) (a : ℤ) :
    aLinearCochains (F.toFunctor.obj (Opposite.op (shiftModule M a)))
      (F.toFunctor.obj (Opposite.op M)) (-a) :=
  ((-a) * (-a - 1) / 2).negOnePow • F.map (moduleTranslation M a)

def translationInv (M : LeftModule A) (a : ℤ) :
    aLinearCochains (F.toFunctor.obj (Opposite.op M))
      (F.toFunctor.obj (Opposite.op (shiftModule M a))) a :=
  (a * (a - 1) / 2).negOnePow • F.map (moduleTranslationInv M a)

theorem translation_sign_mul (a : ℤ) :
    ((-a) * (-a - 1) / 2).negOnePow * (a * (a - 1) / 2).negOnePow = (a * -a).negOnePow := by
  rw [← Int.negOnePow_add]
  apply (Int.negOnePow_eq_iff _ _).2
  refine ⟨a * a, ?_⟩
  have h := shiftSignExponent_add (-a) a
  norm_num only [neg_add_cancel, zero_mul, Int.zero_ediv] at h
  nlinarith

theorem translation_comp_inv (M : LeftModule A) (a : ℤ) :
    moduleCochainComp (F.translation M a) (F.translationInv M a) (neg_add_cancel a) =
      (strictMapToModuleCocycle (𝟙 (F.toFunctor.obj (Opposite.op (shiftModule M a))))).val := by
  have hc := congrArg Subtype.val (F.map_comp (moduleTranslationInv M a) (moduleTranslation M a) (add_neg_cancel a))
  rw [moduleTranslationInv_comp] at hc
  change (F.map (strictMapToModuleCocycle (𝟙 (shiftModule M a))).val).val =
    (a * -a).negOnePow • (F.map (moduleTranslation M a)).val.comp
      (F.map (moduleTranslationInv M a)).val (neg_add_cancel a) at hc
  have hi := congrArg Subtype.val (F.map_ofHom (𝟙 (shiftModule M a)))
  have hid := congrArg (fun g => Cochain.ofHom g.hom)
    (F.toFunctor.map_id (Opposite.op (shiftModule M a)))
  have hi' := hi.trans hid
  rw [hi'] at hc
  apply Subtype.ext
  change (((-a) * (-a - 1) / 2).negOnePow • (F.map (moduleTranslation M a)).val).comp
      ((a * (a - 1) / 2).negOnePow • (F.map (moduleTranslationInv M a)).val) (neg_add_cancel a) = _
  rw [Cochain.units_smul_comp, Cochain.comp_units_smul, smul_smul, translation_sign_mul]
  exact hc.symm

theorem translationInv_comp (M : LeftModule A) (a : ℤ) :
    moduleCochainComp (F.translationInv M a) (F.translation M a) (add_neg_cancel a) =
      (strictMapToModuleCocycle (𝟙 (F.toFunctor.obj (Opposite.op M)))).val := by
  have hc := congrArg Subtype.val (F.map_comp (moduleTranslation M a) (moduleTranslationInv M a) (neg_add_cancel a))
  rw [moduleTranslation_comp_inv] at hc
  change (F.map (strictMapToModuleCocycle (𝟙 M)).val).val =
    (-a * a).negOnePow • (F.map (moduleTranslationInv M a)).val.comp
      (F.map (moduleTranslation M a)).val (add_neg_cancel a) at hc
  have hi := congrArg Subtype.val (F.map_ofHom (𝟙 M))
  have hid := congrArg (fun g => Cochain.ofHom g.hom) (F.toFunctor.map_id (Opposite.op M))
  have hi' := hi.trans hid
  rw [hi'] at hc
  apply Subtype.ext
  change ((a * (a - 1) / 2).negOnePow • (F.map (moduleTranslationInv M a)).val).comp
      (((-a) * (-a - 1) / 2).negOnePow • (F.map (moduleTranslation M a)).val) (add_neg_cancel a) = _
  rw [Cochain.units_smul_comp, Cochain.comp_units_smul, smul_smul, mul_comm,
    translation_sign_mul, mul_comm a (-a)]
  exact hc.symm

theorem translation_closed (M : LeftModule A) (a : ℤ) :
    moduleHomDifferential _ _ (-a) (-a + 1) (F.translation M a) = 0 := by
  apply Subtype.ext
  change δ (-a) (-a + 1) (((-a) * (-a - 1) / 2).negOnePow • (F.map (moduleTranslation M a)).val) = 0
  rw [δ_units_smul]
  have hc := congrArg Subtype.val (F.map_differential (moduleTranslation M a))
  rw [moduleTranslation_closed, map_zero] at hc
  change δ (-a) (-a + 1) (F.map (moduleTranslation M a)).val = 0 at hc
  rw [hc, smul_zero]

theorem translationInv_closed (M : LeftModule A) (a : ℤ) :
    moduleHomDifferential _ _ a (a + 1) (F.translationInv M a) = 0 := by
  apply Subtype.ext
  change δ a (a + 1) ((a * (a - 1) / 2).negOnePow • (F.map (moduleTranslationInv M a)).val) = 0
  rw [δ_units_smul]
  have hc := congrArg Subtype.val (F.map_differential (moduleTranslationInv M a))
  rw [moduleTranslationInv_closed, map_zero] at hc
  change δ a (a + 1) (F.map (moduleTranslationInv M a)).val = 0 at hc
  rw [hc, smul_zero]

end MaoLuKoszulExact.ModuleDGContravariantToModule
