import MaoLuKoszulPerfect.DoubleHomogeneous

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

set_option maxHeartbeats 1200000 in
theorem doubleHomogeneous_comp (M : Bimod A B) {N N' N'' : LeftModule A} {n m k : ℤ}
    (f : aLinearCochains N N' n) (g : aLinearCochains N' N'' m) (h : n+m=k) :
    doubleHomogeneous M (moduleCochainComp f g h) =
      moduleCochainComp (doubleHomogeneous M f) (doubleHomogeneous M g) h := by
  have he : homOpPrecompHomogeneous (oppositeBimodule M)
      (homOpPrecompHomogeneous M (moduleCochainComp f g h)) =
    moduleCochainComp (homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M f))
      (homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M g)) h := by
    rw [homogeneousPrecomp_comp M,homogeneousPrecomp_units_smul,homogeneousPrecomp_comp,
      smul_smul,mul_comm m n,Int.units_mul_self,one_smul]
  apply Subtype.ext
  change (homOpPrecompHomogeneous (oppositeBimodule M)
      (homOpPrecompHomogeneous M (moduleCochainComp f g h))).val =
    (moduleCochainComp (homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M f))
      (homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M g)) h).val
  exact congrArg Subtype.val he

set_option maxHeartbeats 1200000 in
theorem doubleHomogeneous_d (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (f : aLinearCochains N N' k) :
    moduleHomDifferential (strictDoubleHomModule M N) (strictDoubleHomModule M N') k (k+1)
      (doubleHomogeneous M f) =
    doubleHomogeneous M (moduleHomDifferential N N' k (k+1) f) := by
  have he := homOpPrecompHomogeneous_d (oppositeBimodule M) (homOpPrecompHomogeneous M f)
  rw [homOpPrecompHomogeneous_d M f] at he
  apply Subtype.ext
  change (moduleHomDifferential
      (homOpGradedAction (oppositeBimodule M) (homOpGradedAction M N).toModule).toModule
      (homOpGradedAction (oppositeBimodule M) (homOpGradedAction M N').toModule).toModule k (k+1)
      (homOpPrecompHomogeneous (oppositeBimodule M) (homOpPrecompHomogeneous M f))).val =
    (homOpPrecompHomogeneous (oppositeBimodule M)
      (homOpPrecompHomogeneous M (moduleHomDifferential N N' k (k+1) f))).val
  exact congrArg Subtype.val he

end
end MaoLuKoszulPerfect
