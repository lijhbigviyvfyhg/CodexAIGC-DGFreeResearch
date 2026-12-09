import MaoLuKoszulShift.TranslationHomogeneous

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

def translationHomForward (N P : LeftModule A) (n q : ℤ)
    (z : aLinearCochains N P q) : aLinearCochains (shiftModule N n) P (q+n) :=
  (n*q).negOnePow • moduleCochainComp (moduleTranslationInv N n) z (by omega)

def translationHomInverse (N P : LeftModule A) (n q : ℤ)
    (z : aLinearCochains (shiftModule N n) P (q+n)) : aLinearCochains N P q :=
  (n*q).negOnePow • moduleCochainComp (moduleTranslation N n) z (by omega)

theorem translationHom_left_inv (N P : LeftModule A) (n q : ℤ)
    (z : aLinearCochains N P q) :
    translationHomInverse N P n q (translationHomForward N P n q z) = z := by
  unfold translationHomForward translationHomInverse
  rw [moduleCochainComp_units_smul_right,smul_smul,Int.units_mul_self,one_smul,
    ← moduleCochainComp_assoc (nm := 0) (ml := q+n) (nml := q)
      (moduleTranslation N n) (moduleTranslationInv N n) z (by omega) (by omega) (by omega),
    moduleTranslation_comp_inv]
  apply Subtype.ext
  exact Cochain.id_comp z.val

theorem translationHom_right_inv (N P : LeftModule A) (n q : ℤ)
    (z : aLinearCochains (shiftModule N n) P (q+n)) :
    translationHomForward N P n q (translationHomInverse N P n q z) = z := by
  unfold translationHomForward translationHomInverse
  rw [moduleCochainComp_units_smul_right,smul_smul,Int.units_mul_self,one_smul,
    ← moduleCochainComp_assoc (nm := 0) (ml := q) (nml := q+n)
      (moduleTranslationInv N n) (moduleTranslation N n) z (by omega) (by omega) (by omega),
    moduleTranslationInv_comp]
  apply Subtype.ext
  exact Cochain.id_comp z.val

def translationHomLinearEquiv (N P : LeftModule A) (n q : ℤ) :
    aLinearCochains N P q ≃ₗ[R] aLinearCochains (shiftModule N n) P (q+n) where
  toFun := translationHomForward N P n q
  invFun := translationHomInverse N P n q
  left_inv := translationHom_left_inv N P n q
  right_inv := translationHom_right_inv N P n q
  map_add' z w := by
    apply Subtype.ext
    change (n*q).negOnePow • (moduleTranslationInv N n).val.comp (z.val+w.val) (by omega) = _
    rw [Cochain.comp_add,smul_add]
    rfl
  map_smul' c z := by
    apply Subtype.ext
    change (n*q).negOnePow • (moduleTranslationInv N n).val.comp (c • z.val) (by omega) = _
    rw [Cochain.comp_smul,smul_comm]
    rfl

end
end MaoLuKoszulShift
