import DGAlgebra.ModuleShiftForget
import DGAlgebra.ModuleTranslation

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

theorem moduleTranslationInv_zero (M : LeftModule A) :
    moduleTranslationInv M 0 = (strictMapToModuleCocycle (moduleShiftZeroIso M).hom).val := by
  apply Subtype.ext
  apply Cochain.ext₀
  intro p
  rw [moduleTranslationInv_v]
  change (M.X.XIsoOfEq (add_zero p)).hom = ((moduleShiftZeroIso M).hom.hom).f p
  rw [moduleShiftZeroIso_hom_hom,
    CochainComplex.shiftFunctorZero_hom_app_f]

theorem moduleTranslationInv_naturality {M N : LeftModule A} (f : M ⟶ N) (n : ℤ) :
    moduleCochainComp (strictMapToModuleCocycle (f⟦n⟧')).val (moduleTranslationInv N n) (zero_add n) =
      moduleCochainComp (moduleTranslationInv M n) (strictMapToModuleCocycle f).val (add_zero n) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  subst q
  change ((Cochain.ofHom (f⟦n⟧').hom).comp (moduleTranslationInv N n).val (zero_add n)).v
      p (p + n) rfl =
    ((moduleTranslationInv M n).val.comp (Cochain.ofHom f.hom) (add_zero n)).v p (p + n) rfl
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    moduleTranslationInv_v, moduleTranslationInv_v]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
  rw [← moduleShiftStrictMap_eq A f n]
  change f.hom.f (p + n) ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.f (p + n)
  exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem moduleTranslationInv_add (M : LeftModule A) (a b : ℤ) :
    moduleTranslationInv M (a + b) =
      moduleCochainComp (strictMapToModuleCocycle (moduleShiftAddIso M a b).hom).val
        (moduleCochainComp (moduleTranslationInv (shiftModule M a) b) (moduleTranslationInv M a)
          (show b + a = a + b by omega)) (zero_add (a + b)) := by
  apply Subtype.ext
  apply Cochain.ext
  intro p q hpq
  rw [moduleTranslationInv_v]
  change _ = ((Cochain.ofHom (moduleShiftAddIso M a b).hom.hom).comp
    ((moduleTranslationInv (shiftModule M a) b).val.comp (moduleTranslationInv M a).val
      (show b + a = a + b by omega)) (zero_add (a + b))).v p q hpq
  rw [Cochain.zero_cochain_comp_v, Cochain.ofHom_v,
    Cochain.comp_v _ _ (show b + a = a + b by omega) p (p + b) q rfl (by omega),
    moduleTranslationInv_v, moduleTranslationInv_v, moduleShiftAddIso_hom_hom,
    CochainComplex.shiftFunctorAdd_hom_app_f]
  change (M.X.XIsoOfEq hpq).hom =
    (M.X.XIsoOfEq (show p + (a + b) = (p + b) + a by omega)).hom ≫
      𝟙 (M.X.X ((p + b) + a)) ≫ (M.X.XIsoOfEq (show (p + b) + a = q by omega)).hom
  simp [HomologicalComplex.XIsoOfEq]

end DGAlgebra
