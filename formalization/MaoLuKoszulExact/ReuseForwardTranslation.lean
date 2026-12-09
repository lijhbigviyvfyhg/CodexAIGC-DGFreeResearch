import MaoLuKoszulPerfect

open DGAlgebra

/-! Forward translation identities used by genuine contravariant DG functors. -/

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleTranslation_zero (M : LeftModule A) :
    moduleTranslation M 0 = (strictMapToModuleCocycle (moduleShiftZeroIso M).inv).val := by
  apply Subtype.ext
  apply Cochain.ext₀
  intro p
  rw [moduleTranslation_v]
  change (M.X.XIsoOfEq (show p = p + 0 by omega)).hom = ((moduleShiftZeroIso M).inv.hom).f p
  rw [moduleShiftZeroIso_inv_hom, CochainComplex.shiftFunctorZero_inv_app_f]

theorem moduleTranslation_strict_naturality {M N : LeftModule A} (f : M ⟶ N) (a : ℤ) :
    moduleCochainComp (moduleTranslation M a) (strictMapToModuleCocycle (f⟦a⟧')).val (add_zero (-a)) =
      moduleCochainComp (strictMapToModuleCocycle f).val (moduleTranslation N a) (zero_add (-a)) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  change ((moduleTranslation M a).val.comp (Cochain.ofHom (f⟦a⟧').hom) (add_zero (-a))).v p q hpq =
    ((Cochain.ofHom f.hom).comp (moduleTranslation N a).val (zero_add (-a))).v p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Cochain.ofHom_v,
    moduleTranslation_v, moduleTranslation_v]
  obtain rfl : p = q + a := by omega
  rw [← moduleShiftStrictMap_eq A f a]
  change 𝟙 _ ≫ f.hom.f (q + a) = f.hom.f (q + a) ≫ 𝟙 _
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem moduleTranslation_add (M : LeftModule A) (a b : ℤ) :
    moduleTranslation M (a + b) =
      moduleCochainComp
        (moduleCochainComp (moduleTranslation M a) (moduleTranslation (shiftModule M a) b)
          (show -a + -b = -(a + b) by omega))
        (strictMapToModuleCocycle (moduleShiftAddIso M a b).inv).val (add_zero (-(a + b))) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  rw [moduleTranslation_v]
  change _ = (((moduleTranslation M a).val.comp (moduleTranslation (shiftModule M a) b).val
      (show -a + -b = -(a + b) by omega)).comp
      (Cochain.ofHom (moduleShiftAddIso M a b).inv.hom) (add_zero (-(a + b)))).v p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    Cochain.comp_v _ _ (show -a + -b = -(a + b) by omega) p (p - a) q (by omega) (by omega),
    moduleTranslation_v, moduleTranslation_v, moduleShiftAddIso_inv_hom,
    CochainComplex.shiftFunctorAdd_inv_app_f]
  simp [HomologicalComplex.XIsoOfEq]

end MaoLuKoszulExact
