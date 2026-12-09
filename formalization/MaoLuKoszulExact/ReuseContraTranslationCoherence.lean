import MaoLuKoszulExact.ReuseContraTranslation
import MaoLuKoszulExact.ReuseForwardTranslation

open DGAlgebra

/-! The corrected contravariant translations are natural and compose without a residual sign. -/

universe u
set_option maxHeartbeats 1200000
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact.ModuleDGContravariantToModule
variable {R : Type u} [CommRing R] {A B : Algebra R} (F : ModuleDGContravariantToModule A B)

theorem translation_zero (M : LeftModule A) :
    F.translation M 0 = (strictMapToModuleCocycle (F.toFunctor.map (moduleShiftZeroIso M).inv.op)).val := by
  have h := congrArg (F.mapCochain M (shiftModule M 0) 0) (moduleTranslation_zero M)
  have h' := h.trans (F.map_ofHom (moduleShiftZeroIso M).inv)
  simpa only [translation, neg_zero, zero_mul, Int.zero_ediv, Int.negOnePow_zero, one_smul] using h'

theorem translation_naturality {M N : LeftModule A} (f : M ⟶ N) (a : ℤ) :
    moduleCochainComp (strictMapToModuleCocycle (F.toFunctor.map (f⟦a⟧').op)).val
        (F.translation M a) (zero_add (-a)) =
      moduleCochainComp (F.translation N a) (strictMapToModuleCocycle (F.toFunctor.map f.op)).val (add_zero (-a)) := by
  have hc := congrArg (F.mapCochain M (shiftModule N a) (-a)) (moduleTranslation_strict_naturality f a)
  simp only [F.map_comp, F.map_ofHom, mul_zero, zero_mul, Int.negOnePow_zero, one_smul] at hc
  have hv := congrArg Subtype.val hc
  change (Cochain.ofHom (F.toFunctor.map (f⟦a⟧').op).hom).comp (F.map (moduleTranslation M a)).val (zero_add (-a)) =
    (F.map (moduleTranslation N a)).val.comp (Cochain.ofHom (F.toFunctor.map f.op).hom) (add_zero (-a)) at hv
  apply Subtype.ext
  change (Cochain.ofHom (F.toFunctor.map (f⟦a⟧').op).hom).comp
      (((-a) * (-a - 1) / 2).negOnePow • (F.map (moduleTranslation M a)).val) (zero_add (-a)) =
    (((-a) * (-a - 1) / 2).negOnePow • (F.map (moduleTranslation N a)).val).comp
      (Cochain.ofHom (F.toFunctor.map f.op).hom) (add_zero (-a))
  rw [Cochain.comp_units_smul, Cochain.units_smul_comp]
  exact congrArg (fun z => ((-a) * (-a - 1) / 2).negOnePow • z) hv

theorem translation_add (M : LeftModule A) (a b : ℤ) :
    F.translation M (a + b) =
      moduleCochainComp (strictMapToModuleCocycle (F.toFunctor.map (moduleShiftAddIso M a b).inv.op)).val
        (moduleCochainComp (F.translation (shiftModule M a) b) (F.translation M a)
          (show -b + -a = -(a + b) by omega)) (zero_add (-(a + b))) := by
  have hc := congrArg (F.mapCochain M (shiftModule M (a + b)) (-(a + b))) (moduleTranslation_add M a b)
  simp only [F.map_comp, F.map_ofHom, mul_zero, Int.negOnePow_zero, one_smul,
    neg_mul, mul_neg, neg_neg] at hc
  have hv := congrArg Subtype.val hc
  change (F.map (moduleTranslation M (a + b))).val =
    (Cochain.ofHom (F.toFunctor.map (moduleShiftAddIso M a b).inv.op).hom).comp
      ((a * b).negOnePow • (F.map (moduleTranslation (shiftModule M a) b)).val.comp
        (F.map (moduleTranslation M a)).val (show -b + -a = -(a + b) by omega)) (zero_add (-(a + b))) at hv
  have hs : ((-(a + b)) * (-(a + b) - 1) / 2).negOnePow * (a * b).negOnePow =
      ((-b) * (-b - 1) / 2).negOnePow * ((-a) * (-a - 1) / 2).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add]
    apply (Int.negOnePow_eq_iff _ _).2
    refine ⟨a * b, ?_⟩
    have h := shiftSignExponent_add (-a) (-b)
    rw [← neg_add, show (-a) * (-b) = a * b by ring] at h
    nlinarith
  apply Subtype.ext
  change ((-(a + b)) * (-(a + b) - 1) / 2).negOnePow • (F.map (moduleTranslation M (a + b))).val =
    (Cochain.ofHom (F.toFunctor.map (moduleShiftAddIso M a b).inv.op).hom).comp
      ((((-b) * (-b - 1) / 2).negOnePow • (F.map (moduleTranslation (shiftModule M a) b)).val).comp
        (((-a) * (-a - 1) / 2).negOnePow • (F.map (moduleTranslation M a)).val)
        (show -b + -a = -(a + b) by omega)) (zero_add (-(a + b)))
  rw [hv]
  simp only [Cochain.comp_units_smul, Cochain.units_smul_comp, smul_smul]
  rw [hs, mul_comm ((-b) * (-b - 1) / 2).negOnePow ((-a) * (-a - 1) / 2).negOnePow]

theorem translation_add' (M : LeftModule A) (a b c : ℤ) (h : a + b = c) :
    F.translation M c =
      moduleCochainComp (strictMapToModuleCocycle
          (F.toFunctor.map ((shiftFunctorAdd' (LeftModule A) a b c h).inv.app M).op)).val
        (moduleCochainComp (F.translation (shiftModule M a) b) (F.translation M a)
          (show -b + -a = -c by omega)) (zero_add (-c)) := by
  subst c
  simpa only [shiftFunctorAdd'_eq_shiftFunctorAdd] using F.translation_add M a b

end MaoLuKoszulExact.ModuleDGContravariantToModule
