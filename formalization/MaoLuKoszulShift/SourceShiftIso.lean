import MaoLuKoszulShift.NormalizedShift

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def moduleShiftCancelIso (N : LeftModule A) (n : ℤ) :
    shiftModule (shiftModule N n) (-n) ≅ N :=
  (moduleShiftAddIso N n (-n)).symm ≪≫
    eqToIso (congrArg (fun s => shiftModule N s) (add_neg_cancel n)) ≪≫ moduleShiftZeroIso N

/-- The source shift reverses under contravariant Hom, with the original module actions. -/
def homSourceShiftIso (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    (homOpGradedAction M (shiftModule N n)).toModule ≅
      shiftModule (homOpGradedAction M N).toModule (-n) :=
  (moduleShiftCancelIso (homOpGradedAction M (shiftModule N n)).toModule n).symm ≪≫
    (moduleShiftFunctor (A := opposite B) (-n)).mapIso (signedHomShiftIso M N n).symm

end
end MaoLuKoszulShift
