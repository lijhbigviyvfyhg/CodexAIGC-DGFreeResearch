import DGAlgebra.ModuleTranslation

/-! Shifting the source of an A-linear homogeneous map. -/

universe u

open CategoryTheory HomologicalComplex
open CochainComplex.HomComplex

noncomputable section

namespace DGAlgebra

variable {R : Type u} [CommRing R] {A : Algebra R} {M N : LeftModule A}

def moduleCochainLeftShift {m : ℤ} (f : aLinearCochains M N m)
    (n m' : ℤ) (hm : m + n = m') : aLinearCochains (shiftModule M n) N m' :=
  (n * m' + (n * (n - 1)) / 2).negOnePow •
    moduleCochainComp (moduleTranslationInv M n) f (by omega)

theorem moduleCochainLeftShift_val {m : ℤ} (f : aLinearCochains M N m)
    (n m' : ℤ) (hm : m + n = m') :
    (moduleCochainLeftShift f n m' hm).val = f.val.leftShift n m' hm := by
  apply Cochain.ext
  intro p q hpq
  change ((n * m' + (n * (n - 1)) / 2).negOnePow •
    (moduleTranslationInv M n).val.comp f.val (by omega)).v p q hpq = _
  rw [Cochain.units_smul_v,
    Cochain.comp_v _ _ (show n + m = m' by omega) p (p + n) q rfl (by omega),
    moduleTranslationInv_v, Cochain.leftShift_v _ n m' hm p q hpq (p + n) (by omega)]
  simp only [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom]
  rfl

end DGAlgebra
