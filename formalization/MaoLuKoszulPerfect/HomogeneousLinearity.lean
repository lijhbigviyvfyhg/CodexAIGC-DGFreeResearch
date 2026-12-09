import MaoLuKoszulFunctors.HomPrecompHomotopy

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem homogeneousPrecomp_add (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (s t : aLinearCochains N' N k) :
    homOpPrecompHomogeneous M (s+t) = homOpPrecompHomogeneous M s + homOpPrecompHomogeneous M t := by
  apply Subtype.ext
  exact moduleHomPrecompHomogeneous_add s t (leftUnderlying M)

theorem homogeneousPrecomp_smul (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (r : R) (s : aLinearCochains N' N k) :
    homOpPrecompHomogeneous M (r • s) = r • homOpPrecompHomogeneous M s := by
  apply Subtype.ext
  ext j q h z
  apply Subtype.ext
  change (k*j).negOnePow • (r • s.val).comp z.val (by omega) =
    r • ((k*j).negOnePow • s.val.comp z.val (by omega))
  rw [Cochain.smul_comp,smul_comm]

theorem homogeneousPrecomp_units_smul (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (r : ℤˣ) (s : aLinearCochains N' N k) :
    homOpPrecompHomogeneous M (r • s) = r • homOpPrecompHomogeneous M s := by
  apply Subtype.ext
  ext j q h z
  apply Subtype.ext
  change (k*j).negOnePow • (r • s.val).comp z.val (by omega) =
    r • ((k*j).negOnePow • s.val.comp z.val (by omega))
  rw [Cochain.units_smul_comp,smul_comm]

def homogeneousPrecompLinear (M : Bimod A B) (N N' : LeftModule A) (k : ℤ) :
    aLinearCochains N' N k →ₗ[R]
      aLinearCochains (homOpGradedAction M N).toModule (homOpGradedAction M N').toModule k where
  toFun := homOpPrecompHomogeneous M
  map_add' := homogeneousPrecomp_add M
  map_smul' := homogeneousPrecomp_smul M

end
end MaoLuKoszulPerfect
