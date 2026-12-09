import MaoLuResidueParameters.EndAlgebra
namespace MaoLuResidueParameters
open CategoryTheory DGAlgebra MaoLuDG MaoLuExt MaoLuFiniteHom
noncomputable section
variable (k : Type) [Field k]

def originalResidueEndAlgEquiv1 :
    Truncated k 3 ≃ₐ[k] End ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) := by
  let A := dgAlgebra (data1 k)
  let N := trivialModule (data1 k)
  let E := (derivedEquivalence A).symm
  letI : E.functor.Additive := inferInstanceAs ((derivedEquivalence A).inverse.Additive)
  letI : E.functor.Linear k := inferInstanceAs ((derivedEquivalence A).inverse.Linear k)
  exact (extPresentation1 k).trans
    ((functorEndAlgEquiv (R := k) E.functor ((strictToHomotopyDerived A).obj N)).trans
      (conjugateEnd (R := k) ((derivedEquivalenceInverseFactors A).app N)))


def originalResidueEndAlgEquiv2 :
    Truncated k 4 ≃ₐ[k] End ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) := by
  let A := dgAlgebra (data2 k)
  let N := trivialModule (data2 k)
  let E := (derivedEquivalence A).symm
  letI : E.functor.Additive := inferInstanceAs ((derivedEquivalence A).inverse.Additive)
  letI : E.functor.Linear k := inferInstanceAs ((derivedEquivalence A).inverse.Linear k)
  exact (extPresentation2 k).trans
    ((functorEndAlgEquiv (R := k) E.functor ((strictToHomotopyDerived A).obj N)).trans
      (conjugateEnd (R := k) ((derivedEquivalenceInverseFactors A).app N)))

theorem originalResidueEndAlgEquiv1_toRingEquiv :
    (originalResidueEndAlgEquiv1 k).toRingEquiv =
      MaoLuDerivedObstruction.originalResidue1EndRingEquiv k := by
  ext a
  rfl

theorem originalResidueEndAlgEquiv2_toRingEquiv :
    (originalResidueEndAlgEquiv2 k).toRingEquiv =
      MaoLuResidueOrbits.originalResidue2EndRingEquiv k := by
  ext a
  rfl

end
end MaoLuResidueParameters
