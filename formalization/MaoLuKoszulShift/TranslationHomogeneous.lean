import MaoLuKoszulFunctors.HomPrecompHomotopy
import DGAlgebra.ModuleCochainShiftLeft
import DGAlgebra.ModuleHomRightShift

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homOpPrecompHomogeneous_zero (M : Bimod A B) (P P' : LeftModule A) (r : ℤ) :
    homOpPrecompHomogeneous M (0 : aLinearCochains P' P r) = 0 := by
  apply Subtype.ext
  ext j q h z
  apply Subtype.ext
  change (r*j).negOnePow • (0 : Cochain P'.X P.X r).comp z.val (by omega) = 0
  simp

def homTranslationCochain (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    aLinearCochains (homOpGradedAction M N).toModule
      (homOpGradedAction M (shiftModule N n)).toModule n :=
  homOpPrecompHomogeneous M (moduleTranslationInv N n)

theorem homTranslationCochain_closed (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    moduleHomDifferential (homOpGradedAction M N).toModule
      (homOpGradedAction M (shiftModule N n)).toModule n (n+1)
        (homTranslationCochain M N n) = 0 := by
  rw [homTranslationCochain,homOpPrecompHomogeneous_d,moduleTranslationInv_closed,
    homOpPrecompHomogeneous_zero]

def homTranslationShiftedCochain (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    aLinearCochains (homOpGradedAction M N).toModule
      (shiftModule (homOpGradedAction M (shiftModule N n)).toModule n) 0 :=
  ⟨(homTranslationCochain M N n).val.rightShift n 0 (zero_add n),
    (isALinear_rightShift_iff _ n 0 (zero_add n)).2 (homTranslationCochain M N n).property⟩

theorem homTranslationShifted_closed (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    δ 0 1 (homTranslationShiftedCochain M N n).val = 0 := by
  change δ 0 1 ((homTranslationCochain M N n).val.rightShift n 0 (zero_add n)) = 0
  have hd : δ n (n+1) (homTranslationCochain M N n).val = 0 :=
    congrArg Subtype.val (homTranslationCochain_closed M N n)
  rw [Cochain.δ_rightShift _ n 0 1 (zero_add n) (n+1) (by omega),hd,
    Cochain.rightShift_zero,smul_zero]

end
end MaoLuKoszulShift
