import MaoLuDerivedObstruction.ProjectiveHom

namespace MaoLuDerivedObstruction
open CategoryTheory CategoryTheory.Limits HomologicalComplex DGAlgebra MaoLuDG MaoLuExt MaoLuResolution
open MaoLuFiniteHom MaoLuExactModels
noncomputable section
variable (k : Type) [Field k]

theorem originalResidue1_rigid (n : ℤ) (hn : n ≠ 0) :
    Subsingleton (((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) ⟶
      (((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))))⟦n⟧) := by
  let A := dgAlgebra (data1 k)
  let P := vectorModule (semiFree1 k)
  let N := trivialModule (data1 k)
  haveI : IsIso ((toDerived A).map (dgAugmentation1 k)) :=
    (toDerived_map_isIso_iff A _).2 (dgAugmentation1_quasiIso k)
  let e : (toDerived A).obj P ≅ (toDerived A).obj N := asIso ((toDerived A).map (dgAugmentation1 k))
  have hz : IsZero ((moduleHomComplex P N).homology n) :=
    (exactAt_iff_isZero_homology _ n).1 (trivialHom_exact (semiFree1 k) n hn)
  have hP : Subsingleton ((toDerived A).obj P ⟶ ((toDerived A).obj N)⟦n⟧) :=
    (equiv_subsingleton_iff
      (projectiveStrictDerivedCohomologyEquiv A P N (vectorModule_isKProjective (semiFree1 k)) n).toEquiv).1
        (ModuleCat.isZero_iff_subsingleton.1 hz)
  exact (equiv_subsingleton_iff (e.homCongr (Iso.refl _))).1 hP

def originalResidue1EndRingEquiv :
    Truncated k 3 ≃+* End ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) := by
  let A := dgAlgebra (data1 k)
  let N := trivialModule (data1 k)
  let E := (derivedEquivalence A).symm
  letI : E.functor.Additive := inferInstanceAs ((derivedEquivalence A).inverse.Additive)
  exact (extPresentation1 k).toRingEquiv.trans
    ((endomorphismRingEquiv E ((strictToHomotopyDerived A).obj N)).trans
      (conjugateEnd (R := k) ((derivedEquivalenceInverseFactors A).app N)).toRingEquiv)

theorem originalResidue1_commutativeEnd :
    CommutativeEnd ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) := by
  intro f g
  let e := originalResidue1EndRingEquiv k
  have h : e.symm (End.of g) * e.symm (End.of f) =
      e.symm (End.of f) * e.symm (End.of g) := mul_comm _ _
  have h' := congrArg e h
  simpa only [map_mul, RingEquiv.apply_symm_apply, End.mul_def] using h'

theorem originalResidue1_not_isZero :
    ¬ IsZero ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k))) := by
  intro hz
  have h : (1 : End ((toDerived (dgAlgebra (data1 k))).obj (trivialModule (data1 k)))) = 0 :=
    hz.eq_of_src _ _
  have h' := congrArg (originalResidue1EndRingEquiv k).symm h
  simpa only [map_one, map_zero, one_ne_zero] using h'

end
end MaoLuDerivedObstruction
