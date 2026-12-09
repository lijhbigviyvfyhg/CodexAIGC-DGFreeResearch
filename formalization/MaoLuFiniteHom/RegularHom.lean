import MaoLuFiniteHom.TotalHom

namespace MaoLuFiniteHom
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulFunctors
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

/-- Cohomology is computed by evaluation at the genuine regular DG module. -/
def regularCohomologyHomotopyDerivedEquiv (N : LeftModule A) (n : ℤ) :
    (moduleCohomology A n).obj N ≃ₗ[k]
      ((strictToHomotopyDerived A).obj (regularModule A) ⟶
        ((strictToHomotopyDerived A).obj N)⟦n⟧) := by
  letI := regularHomEvaluationChain_isIso N
  exact (((homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) n).mapIso
      (asIso (regularHomEvaluationChain N))).symm.toLinearEquiv).trans
    ((moduleHomCohomologyEquivShiftedHom (regularModule A) N n).trans
      ((homotopyKProjectiveDerivedHomEquiv A
        ((isKProjective_iff (regularModule A)).1 (isKProjective_regularModule A))).trans
        (Linear.homCongr k (Iso.refl _)
          (((strictToHomotopyDerived A).commShiftIso n).app N))))

/-- The comparison uses the actual equivalence of the two localization models. -/
def regularCohomologyStrictDerivedEquiv (N : LeftModule A) (n : ℤ) :
    (moduleCohomology A n).obj N ≃ₗ[k]
      ((toDerived A).obj (regularModule A) ⟶ ((toDerived A).obj N)⟦n⟧) :=
  (regularCohomologyHomotopyDerivedEquiv A N n).trans
    ((fullyFaithfulLinearHomEquiv (derivedEquivalence A).inverse _ _).trans
      (Linear.homCongr k ((derivedEquivalenceInverseFactors A).app (regularModule A))
        ((((derivedEquivalence A).inverse.commShiftIso n).app
            ((strictToHomotopyDerived A).obj N)) ≪≫
          (shiftFunctor (Derived A) n).mapIso ((derivedEquivalenceInverseFactors A).app N))))

/-- All objects of the localization are covered, with their actual cohomology. -/
def regularDerivedCohomologyEquiv (Y : Derived A) (n : ℤ) :
    (derivedCohomology A n).obj Y ≃ₗ[k]
      ((toDerived A).obj (regularModule A) ⟶ Y⟦n⟧) := by
  letI : (toDerived A).EssSurj := Localization.essSurj (toDerived A) (quasiIsomorphisms A)
  let N := (toDerived A).objPreimage Y
  let e : (toDerived A).obj N ≅ Y := (toDerived A).objObjPreimageIso Y
  exact (((derivedCohomology A n).mapIso e.symm ≪≫
      (derivedCohomologyFactors A n).app N).toLinearEquiv).trans
    ((regularCohomologyStrictDerivedEquiv A N n).trans
      (Linear.homCongr k (Iso.refl _)
        ((shiftFunctor (Derived A) n).mapIso e)))

theorem finiteCohomology_iff_regularTotalHom (Y : Derived A) :
    MaoLuFiniteCohomology.finiteCohomology A Y ↔
      finiteTotalHom (k := k) ((toDerived A).obj (regularModule A)) Y := by
  constructor
  · intro hY
    refine ⟨fun n => ?_, hY.2.subset ?_⟩
    · letI := hY.1 n
      exact Module.Finite.equiv (regularDerivedCohomologyEquiv A Y n)
    · intro n hn hz
      exact hn ((equiv_subsingleton_iff (regularDerivedCohomologyEquiv A Y n).toEquiv).1
        (ModuleCat.isZero_iff_subsingleton.1 hz))
  · intro hY
    refine ⟨fun n => ?_, hY.2.subset ?_⟩
    · letI := hY.1 n
      exact Module.Finite.equiv (regularDerivedCohomologyEquiv A Y n).symm
    · intro n hn hz
      exact hn (ModuleCat.isZero_iff_subsingleton.2
        ((equiv_subsingleton_iff (regularDerivedCohomologyEquiv A Y n).toEquiv).2 hz))

end
end MaoLuFiniteHom
