import MaoLuKoszulFunctors.RestrictionHomIso
import DGAlgebra.ModuleRHomExists

namespace MaoLuKoszulFunctors
open CategoryTheory HomologicalComplex DGAlgebra
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem isKInjective_restrictionIso (e : A ≅ B) (I : LeftModule B) (hI : IsKInjective I) :
    IsKInjective ((restrictScalars e.hom).obj I) := by
  intro N hN
  let NB := (restrictScalars e.inv).obj N
  let IA := (restrictScalars e.hom).obj I
  let eH : moduleHomComplex NB I ≅ moduleHomComplex N IA :=
    restrictionHomIso e NB I ≪≫
      ((Functor.flip (moduleHomFunctor A)).obj IA).mapIso (restrictionRoundTripIso e N).symm.op
  have hNB : moduleAcyclic B ((toModuleHomotopy B).obj NB) := hN
  intro q
  exact (hI NB hNB q).of_iso eH

theorem isKInjective_moduleIso {I J : LeftModule A} (e : I ≅ J) (hI : IsKInjective I) :
    IsKInjective J := by
  apply (isKInjective_iff J).2
  exact (homotopyKInjective A).prop_of_iso ((toModuleHomotopy A).mapIso e)
    ((isKInjective_iff I).1 hI)

end
end MaoLuKoszulFunctors
