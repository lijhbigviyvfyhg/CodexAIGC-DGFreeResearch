import MaoLuKoszulShift.ShiftMap
import MaoLuKoszulShift.TranslationLinearEquiv
import MaoLuKoszulFunctors.RegularHomEvaluation

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homShiftMap_bijective (M : Bimod A B) (N : LeftModule A) (n q : ℤ) :
    Function.Bijective ((homShiftMap M N n).hom.f q) := by
  have hf (z : aLinearCochains N (leftUnderlying M) q) :
      (homShiftMap M N n).hom.f q z =
        translationHomLinearEquiv N (leftUnderlying M) n q z :=
    homShiftMap_component M N n q z
  constructor
  · intro x y hxy
    apply (translationHomLinearEquiv N (leftUnderlying M) n q).injective
    exact (hf x).symm.trans (hxy.trans (hf y))
  · intro y
    obtain ⟨x,hx⟩ := (translationHomLinearEquiv N (leftUnderlying M) n q).surjective y
    exact ⟨x,(hf x).trans hx⟩

theorem homShiftMap_hom_isIso (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    IsIso (homShiftMap M N n).hom := by
  letI (q : ℤ) : IsIso ((homShiftMap M N n).hom.f q) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (homShiftMap_bijective M N n q)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Hom from a shifted source, with the complete opposite algebra action and
the exact Koszul sign on every integer degree. -/
def homShiftIso (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    (homOpGradedAction M N).toModule ≅
      shiftModule (homOpGradedAction M (shiftModule N n)).toModule n := by
  letI := homShiftMap_hom_isIso M N n
  exact moduleIsoOfUnderlying (homShiftMap M N n)

theorem homShiftIso_hom (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    (homShiftIso M N n).hom = homShiftMap M N n := rfl

theorem homShiftMap_isIso (M : Bimod A B) (N : LeftModule A) (n : ℤ) :
    IsIso (homShiftMap M N n) := by
  change IsIso (homShiftIso M N n).hom
  infer_instance

end
end MaoLuKoszulShift
