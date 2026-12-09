import MaoLuKoszulExact.ShiftCochains

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulShift MaoLuKoszulFunctors
open CochainComplex.HomComplex
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem moduleCochainLeftShift_zero {N P : LeftModule A} {q : ℤ} (z : aLinearCochains N P q) :
    moduleCochainLeftShift z 0 q (add_zero q) =
      moduleCochainComp (strictMapToModuleCocycle (moduleShiftZeroIso N).hom).val z (zero_add q) := by
  simp only [moduleCochainLeftShift,zero_mul,Int.zero_ediv,zero_add,add_zero,Int.negOnePow_zero,one_smul,
    moduleTranslationInv_zero]

end
end MaoLuKoszulExact

