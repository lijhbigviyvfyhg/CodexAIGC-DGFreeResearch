import MaoLuKoszulShift.ConeLinearEquiv
import MaoLuKoszulFunctors.RegularHomEvaluation

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homConeMap_bijective (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') (q : ℤ) :
    Function.Bijective ((homConeMap M f).hom.f q) := by
  have he : (fun z => (homConeMap M f).hom.f q z) = homConeComponentLinearEquiv M f q :=
    funext (homConeMap_component_equiv M f q)
  change Function.Bijective (fun z => (homConeMap M f).hom.f q z)
  rw [he]
  exact (homConeComponentLinearEquiv M f q).bijective

theorem homConeMap_hom_isIso (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    IsIso (homConeMap M f).hom := by
  letI (q : ℤ) : IsIso ((homConeMap M f).hom.f q) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (homConeMap_bijective M f q)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The full DG module isomorphism, including its inverse and both signed cone coordinates. -/
def homConeIso (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    (homOpGradedAction M (moduleCone f)).toModule ≅
      shiftModule (moduleCone (homOpPrecomp M f)) (-1) := by
  letI := homConeMap_hom_isIso M f
  exact moduleIsoOfUnderlying (homConeMap M f)

theorem homConeIso_hom (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    (homConeIso M f).hom = homConeMap M f := rfl

theorem homConeMap_isIso (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    IsIso (homConeMap M f) := by
  change IsIso (homConeIso M f).hom
  infer_instance

end
end MaoLuKoszulShift
