import MaoLuFiniteHom

namespace MaoLuDerivedObstruction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuFiniteHom
noncomputable section
variable {k : Type} [Field k] (A : DGAlgebra.Algebra k)

def projectiveStrictDerivedCohomologyEquiv (P N : LeftModule A) (hP : IsKProjective P) (n : ℤ) :
    (moduleHomComplex P N).homology n ≃ₗ[k]
      ((toDerived A).obj P ⟶ ((toDerived A).obj N)⟦n⟧) :=
  (moduleHomCohomologyEquivShiftedHom P N n).trans
    ((homotopyKProjectiveDerivedHomEquiv A ((isKProjective_iff P).1 hP)).trans
      ((Linear.homCongr k (Iso.refl _)
        (((strictToHomotopyDerived A).commShiftIso n).app N)).trans
        ((fullyFaithfulLinearHomEquiv (derivedEquivalence A).inverse _ _).trans
          (Linear.homCongr k ((derivedEquivalenceInverseFactors A).app P)
            ((((derivedEquivalence A).inverse.commShiftIso n).app
                ((strictToHomotopyDerived A).obj N)) ≪≫
              (shiftFunctor (Derived A) n).mapIso ((derivedEquivalenceInverseFactors A).app N))))))

end
end MaoLuDerivedObstruction
