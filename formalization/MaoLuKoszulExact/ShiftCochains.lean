import MaoLuKoszulExact.ShiftSigns
import MaoLuTensorSupport.ModuleTranslationCoherence
import DGAlgebra.ModuleCochainShiftLeft

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra MaoLuDual MaoLuKoszulShift
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

set_option maxHeartbeats 1200000 in
theorem moduleCochainLeftShift_add {N P : LeftModule A} {q : ℤ}
    (z : aLinearCochains N P q) (a b : ℤ) :
    moduleCochainLeftShift z (a+b) (q+(a+b)) rfl =
      moduleCochainComp (strictMapToModuleCocycle (moduleShiftAddIso N a b).hom).val
        (moduleCochainLeftShift (moduleCochainLeftShift z a (q+a) rfl) b (q+(a+b)) (by omega))
        (zero_add (q+(a+b))) := by
  change homShiftSign (a+b) q • moduleCochainComp (moduleTranslationInv N (a+b)) z (add_comm (a+b) q) =
    moduleCochainComp (strictMapToModuleCocycle (moduleShiftAddIso N a b).hom).val
      ((b*(q+(a+b))+(b*(b-1))/2).negOnePow • moduleCochainComp (moduleTranslationInv (shiftModule N a) b)
        (homShiftSign a q • moduleCochainComp (moduleTranslationInv N a) z (add_comm a q)) (show b+(q+a)=q+(a+b) by omega))
      (zero_add (q+(a+b)))
  have hs : (b*(q+(a+b))+(b*(b-1))/2).negOnePow = homShiftSign b (q+a) := by
    simp only [homShiftSign,add_assoc]
  rw [hs,moduleCochainComp_units_smul_right,moduleCochainComp_units_smul_right,
    moduleCochainComp_units_smul_right,smul_smul,homShiftSign_add,mul_comm (homShiftSign a q)]
  congr 1
  rw [moduleTranslationInv_add]
  rw [moduleCochainComp_assoc (nm := a+b) (ml := q+(a+b)) (nml := q+(a+b))
    (strictMapToModuleCocycle (moduleShiftAddIso N a b).hom).val
    (moduleCochainComp (moduleTranslationInv (shiftModule N a) b) (moduleTranslationInv N a) (by omega)) z
    (zero_add (a+b)) (by omega) (by omega)]
  congr 1
  exact moduleCochainComp_assoc (nm := a+b) (ml := q+a) (nml := q+(a+b))
    (moduleTranslationInv (shiftModule N a) b) (moduleTranslationInv N a) z
    (by omega) (by omega) (by omega)

end
end MaoLuKoszulExact




