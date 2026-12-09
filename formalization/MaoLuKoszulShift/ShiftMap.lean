import MaoLuKoszulShift.TranslationHomogeneous
import DGAlgebra.ModuleCohomology

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def homTranslationShiftedCycle (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    moduleCycles (homOpGradedAction M N).toModule
      (shiftModule (homOpGradedAction M (shiftModule N n)).toModule n) 0 :=
  ⟨homTranslationShiftedCochain M N n,Subtype.ext (homTranslationShifted_closed M N n)⟩

def homShiftMap (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    (homOpGradedAction M N).toModule ⟶
      shiftModule (homOpGradedAction M (shiftModule N n)).toModule n :=
  moduleCocycleToStrictMap (homTranslationShiftedCycle M N n)

theorem homShiftMap_cochain (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    Cochain.ofHom (homShiftMap M N n).hom = (homTranslationShiftedCochain M N n).val :=
  moduleCocycleToStrictMap_cochain _ _ (homTranslationShiftedCycle M N n)

theorem homShiftMap_component (M : Bimod A B) (N : LeftModule A) (n q : ℤ)
    (z : aLinearCochains N (leftUnderlying M) q) :
    (homShiftMap M N n).hom.f q z =
      (n*q).negOnePow • moduleCochainComp (moduleTranslationInv N n) z
        (by change n+q=q+n; omega) := by
  have he := Cochain.congr_v (homShiftMap_cochain M N n) q q (add_zero q)
  have he' := congrArg (fun f : (homOpGradedAction M N).toModule.X.X q ⟶
      (shiftModule (homOpGradedAction M (shiftModule N n)).toModule n).X.X q => f z) he
  rw [Cochain.ofHom_v] at he'
  change (homShiftMap M N n).hom.f q z =
    ((homTranslationCochain M N n).val.rightShift n 0 (zero_add n)).v q q (add_zero q) z at he'
  rw [cochain_rightShift_v'] at he'
  exact he'

end
end MaoLuKoszulShift
