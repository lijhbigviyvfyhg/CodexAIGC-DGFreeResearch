import MaoLuKoszulPerfect

open DGAlgebra

/-! Cancellation and regrouping for actual graded translation maps. -/

universe u
open CategoryTheory
open CochainComplex.HomComplex
noncomputable section
namespace MaoLuKoszulExact
variable {R : Type u} [CommRing R] {A : Algebra R} (M : LeftModule A)

theorem cochain_comp_translation_cancel {K L : Complex.{u,u} R} {n m k : ℤ}
    (f : Cochain K M.X n) (g : Cochain M.X L m) (h : n + m = k) :
    (f.comp (moduleTranslation M 1).val (show n + -1 = n - 1 by omega)).comp
      ((moduleTranslationInv M 1).val.comp g (show 1 + m = m + 1 by omega)) (by omega) =
      f.comp g h := by
  have ht := congrArg Subtype.val (moduleTranslation_comp_inv M 1)
  change (moduleTranslation M 1).val.comp (moduleTranslationInv M 1).val (neg_add_cancel 1) =
    Cochain.ofHom (𝟙 M.X) at ht
  rw [Cochain.comp_assoc _ _ _ (show n + -1 = n - 1 by omega)
      (show -1 + (m + 1) = m by omega) (by omega),
    ← Cochain.comp_assoc _ _ _ (neg_add_cancel 1) (show 1 + m = m + 1 by omega) (by omega),
    ht, Cochain.id_comp]

theorem cochain_translation_conjugation_comp {K : Complex.{u,u} R} {n m : ℤ}
    (f : Cochain M.X K n) (g : Cochain K M.X m) (h : n + m = 0) :
    ((moduleTranslationInv M 1).val.comp f (show 1 + n = n + 1 by omega)).comp
      (g.comp (moduleTranslation M 1).val (show m + -1 = m - 1 by omega)) (by omega) =
      ((moduleTranslationInv M 1).val.comp (f.comp g h) (add_zero 1)).comp
        (moduleTranslation M 1).val (add_neg_cancel 1) := by
  rw [Cochain.comp_assoc _ _ _ (show 1 + n = n + 1 by omega)
      (show n + (m - 1) = -1 by omega) (by omega),
    ← Cochain.comp_assoc _ _ _ h (show m + -1 = m - 1 by omega) (by omega),
    ← Cochain.comp_assoc _ _ _ (add_zero 1) (zero_add (-1)) (by decide)]

end MaoLuKoszulExact
