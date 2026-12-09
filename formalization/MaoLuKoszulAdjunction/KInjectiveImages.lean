import MaoLuKoszulAdjunction.HomotopyAdjunction
import DGAlgebra.ModuleKResolving

namespace MaoLuKoszulAdjunction
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CategoryTheory.Limits
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem reverseHom_acyclic (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    (L : LeftModule (opposite B))
    (hL : moduleAcyclic (opposite B) ((toModuleHomotopy (opposite B)).obj L)) :
    moduleAcyclic A ((toModuleHomotopy A).obj
      ((strictReverseHomFunctor M).obj (Opposite.op L))) := by
  intro n
  apply ((homotopyModuleCohomologyFactors A n).app
    ((strictReverseHomFunctor M).obj (Opposite.op L))).isZero_iff.2
  change IsZero ((moduleHomComplex L (leftUnderlying (oppositeBimodule M))).homology n)
  exact (HomologicalComplex.exactAt_iff_isZero_homology _ n).1 (hM L hL n)

/-- K-projectivity of the source and K-injectivity on the opposite side
force the actual enhanced Hom module to be K-injective. -/
theorem homOpProjective_isKInjective (M : Bimod A B)
    (hM : IsKInjective (leftUnderlying (oppositeBimodule M)))
    (N : LeftModule A) (hN : IsKProjective N) :
    IsKInjective (homOpGradedAction M N).toModule := by
  apply (isKInjective_iff _).2
  rintro ⟨L⟩ hL
  letI : Subsingleton ((toModuleHomotopy A).obj N ⟶
      (reverseHomotopyFunctor M).obj (Opposite.op ((toModuleHomotopy (opposite B)).obj L))) :=
    (isKProjective_iff N).1 hN _ (reverseHom_acyclic M hM L hL)
  constructor
  intro f g
  have he : f.op=g.op :=
    ((homotopyHomAdjunction M).homEquiv ((toModuleHomotopy A).obj N)
      (Opposite.op ((toModuleHomotopy (opposite B)).obj L))).injective (Subsingleton.elim _ _)
  exact congrArg Quiver.Hom.unop he

end
end MaoLuKoszulAdjunction
