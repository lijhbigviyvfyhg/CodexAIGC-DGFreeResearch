import MaoLuKoszulShift.ShiftNaturality
import MaoLuKoszulShift.UnitSigns

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section

def homShiftNormalization (n : ℤ) : ℤˣ :=
  (n*n+(n*(n-1))/2).negOnePow

def homShiftSign (n q : ℤ) : ℤˣ :=
  (n*(q+n)+(n*(n-1))/2).negOnePow

theorem homShiftNormalization_mul (n q : ℤ) :
    homShiftNormalization n * (n*q).negOnePow = homShiftSign n q := by
  rw [homShiftNormalization,homShiftSign,← Int.negOnePow_add]
  congr 1
  ring

universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def signedHomShiftNatIso (M : Bimod A B) (n : ℤ) :
    homOpContravariant M ≅ shiftedHomFunctor M n :=
  homShiftNatIso M n ≪≫ unitsScalarNatIso (shiftedHomFunctor M n) (homShiftNormalization n)

def signedHomShiftIso (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    (homOpGradedAction M N).toModule ≅
      shiftModule (homOpGradedAction M (shiftModule N n)).toModule n :=
  (signedHomShiftNatIso M n).app (Opposite.op N)

set_option maxHeartbeats 1200000 in
theorem signedHomShift_component (M : Bimod A B) (N : LeftModule A) (n q : ℤ)
    (z : aLinearCochains N (leftUnderlying M) q) :
    (signedHomShiftIso M N n).hom.hom.f q z =
      homShiftSign n q • moduleCochainComp (moduleTranslationInv N n) z (add_comm n q) := by
  change (unitsScalarIso (shiftModule (homOpGradedAction M (shiftModule N n)).toModule n)
    (homShiftNormalization n)).hom.hom.f q
    ((homShiftMap M N n).hom.f q z) = _
  rw [unitsScalarIso_component,homShiftMap_component,smul_smul,homShiftNormalization_mul]

theorem signedHomShift_component_leftShift (M : Bimod A B) (N : LeftModule A) (n q : ℤ)
    (z : aLinearCochains N (leftUnderlying M) q) :
    (signedHomShiftIso M N n).hom.hom.f q z = moduleCochainLeftShift z n (q+n) rfl := by
  rw [signedHomShift_component]
  rfl

theorem signedHomShift_component_val (M : Bimod A B) (N : LeftModule A) (n q : ℤ)
    (z : aLinearCochains N (leftUnderlying M) q) :
    ((signedHomShiftIso M N n).hom.hom.f q z).val = z.val.leftShift n (q+n) rfl := by
  rw [signedHomShift_component_leftShift,moduleCochainLeftShift_val]

end
end MaoLuKoszulShift
