import MaoLuTensorSupport.ModuleDGFunctorConeIdentities
import MaoLuTensorSupport.ModuleTranslationCoherence

universe u
open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex
noncomputable section
namespace DGAlgebra.ModuleDGFunctor
variable {R : Type u} [CommRing R] {A : Algebra R} (F : ModuleDGFunctor A)

def shiftHom (M : LeftModule A) (n : ℤ) : F.toFunctor.obj (shiftModule M n) ⟶ (F.toFunctor.obj M)⟦n⟧ :=
  Cocycle.homOf ((Cocycle.mk (F.map (moduleTranslationInv M n)) (n + 1) rfl (by
    rw [F.map_differential' rfl, moduleTranslationInv_closed]
    exact map_zero _)).rightShift n 0 (zero_add n))

theorem shiftHom_f (M : LeftModule A) (n p : ℤ) :
    (F.shiftHom M n).f p = (F.map (moduleTranslationInv M n)).v p (p + n) rfl := by
  change ((F.map (moduleTranslationInv M n)).rightShift n 0 (zero_add n)).v p p (add_zero p) = _
  rw [cochain_rightShift_v']

def shiftComponentIso (M : LeftModule A) (n p : ℤ) :
    (F.toFunctor.obj (shiftModule M n)).X p ≅ (F.toFunctor.obj M).X (p + n) where
  hom := (F.map (moduleTranslationInv M n)).v p (p + n) rfl
  inv := (F.map (moduleTranslation M n)).v (p + n) p (by omega)
  hom_inv_id := by
    have he : F.map (moduleCochainComp (moduleTranslationInv M n) (moduleTranslation M n)
        (add_neg_cancel n)) = Cochain.ofHom (𝟙 (F.toFunctor.obj (shiftModule M n))) := by
      rw [moduleTranslationInv_comp]
      exact F.map_identity _
    have hc := (F.map_comp (moduleTranslationInv M n) (moduleTranslation M n)
      (add_neg_cancel n)).symm.trans he
    have hv := Cochain.congr_v hc p p (add_zero p)
    rw [Cochain.comp_v _ _ (add_neg_cancel n) p (p + n) p rfl (by omega), Cochain.ofHom_v] at hv
    exact hv
  inv_hom_id := by
    have he : F.map (moduleCochainComp (moduleTranslation M n) (moduleTranslationInv M n)
        (neg_add_cancel n)) = Cochain.ofHom (𝟙 (F.toFunctor.obj M)) := by
      rw [moduleTranslation_comp_inv]
      exact F.map_identity _
    have hc := (F.map_comp (moduleTranslation M n) (moduleTranslationInv M n)
      (neg_add_cancel n)).symm.trans he
    have hv := Cochain.congr_v hc (p + n) (p + n) (add_zero (p + n))
    rw [Cochain.comp_v _ _ (neg_add_cancel n) (p + n) p (p + n) (by omega) rfl,
      Cochain.ofHom_v] at hv
    exact hv

instance shiftHom_isIso (M : LeftModule A) (n : ℤ) : IsIso (F.shiftHom M n) := by
  letI : ∀ p, IsIso ((F.shiftHom M n).f p) := by
    intro p
    rw [F.shiftHom_f]
    exact inferInstanceAs (IsIso (F.shiftComponentIso M n p).hom)
  exact HomologicalComplex.Hom.isIso_of_components _

def shiftIso (M : LeftModule A) (n : ℤ) :
    F.toFunctor.obj (shiftModule M n) ≅ (F.toFunctor.obj M)⟦n⟧ := asIso (F.shiftHom M n)

end DGAlgebra.ModuleDGFunctor
