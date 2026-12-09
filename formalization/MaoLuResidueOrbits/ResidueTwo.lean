import MaoLuTensorAction

namespace MaoLuResidueOrbits
open CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra MaoLuDG MaoLuExt MaoLuResolution
open MaoLuFiniteHom MaoLuExactModels MaoLuDerivedObstruction
noncomputable section
variable (k : Type) [Field k]

theorem originalResidue2_rigid (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) ⟶
      (((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))))⟦n⟧) := by
  let A := dgAlgebra (data2 k)
  let P := vectorModule (semiFree2 k)
  let N := trivialModule (data2 k)
  haveI : IsIso ((toDerived A).map (dgAugmentation2 k)) :=
    (toDerived_map_isIso_iff A _).2 (dgAugmentation2_quasiIso k)
  let e : (toDerived A).obj P ≅ (toDerived A).obj N := asIso ((toDerived A).map (dgAugmentation2 k))
  have hz : IsZero ((moduleHomComplex P N).homology n) :=
    (exactAt_iff_isZero_homology _ n).1 (trivialHom_exact (semiFree2 k) n hn)
  have hP : Subsingleton ((toDerived A).obj P ⟶ ((toDerived A).obj N)⟦n⟧) :=
    (equiv_subsingleton_iff
      (projectiveStrictDerivedCohomologyEquiv A P N (vectorModule_isKProjective (semiFree2 k)) n).toEquiv).1
        (ModuleCat.isZero_iff_subsingleton.1 hz)
  exact (equiv_subsingleton_iff (e.homCongr (Iso.refl _))).1 hP

def originalResidue2EndRingEquiv :
    Truncated k 4 ≃+* End ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) := by
  let A := dgAlgebra (data2 k)
  let N := trivialModule (data2 k)
  let E := (derivedEquivalence A).symm
  letI : E.functor.Additive := inferInstanceAs ((derivedEquivalence A).inverse.Additive)
  exact (extPresentation2 k).toRingEquiv.trans
    ((endomorphismRingEquiv E ((strictToHomotopyDerived A).obj N)).trans
      (conjugateEnd (R := k) ((derivedEquivalenceInverseFactors A).app N)).toRingEquiv)

theorem originalResidue2_commutativeEnd :
    CommutativeEnd ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) := by
  intro f g
  let e := originalResidue2EndRingEquiv k
  have h : e.symm (End.of g) * e.symm (End.of f) =
      e.symm (End.of f) * e.symm (End.of g) := mul_comm _ _
  have h' := congrArg e h
  simpa only [map_mul, RingEquiv.apply_symm_apply, End.mul_def] using h'

theorem originalResidue2_not_isZero :
    ¬ IsZero ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k))) := by
  intro hz
  have h : (1 : End ((toDerived (dgAlgebra (data2 k))).obj (trivialModule (data2 k)))) = 0 :=
    hz.eq_of_src _ _
  have h' := congrArg (originalResidue2EndRingEquiv k).symm h
  simpa only [map_one, map_zero, one_ne_zero] using h'

end
end MaoLuResidueOrbits
