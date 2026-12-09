import MaoLuKoszulPerfect.DoubleValues

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual MaoLuKoszulAdjunction
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The actual canonical evaluation is natural for every homogeneous
signed module cochain, including nonclosed cochains of arbitrary degree. -/
theorem bidualEvaluation_homogeneous_naturality (M : Bimod A B)
    {N N' : LeftModule A} {k : ℤ} (f : aLinearCochains N N' k) :
    (Cochain.ofHom (bidualEvaluation M N).hom).comp (doubleHomogeneous M f).val (zero_add k) =
      f.val.comp (Cochain.ofHom (bidualEvaluation M N').hom) (add_zero k) := by
  apply Cochain.ext
  intro r q h
  rw [Cochain.zero_cochain_comp_v,Cochain.comp_zero_cochain_v]
  simp only [Cochain.ofHom_v]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (doubleHomogeneous M f).val.v r q h ((bidualEvaluation M N).hom.f r x) =
    (bidualEvaluation M N').hom.f q (f.val.v r q h x)
  apply Subtype.ext
  apply Cochain.ext
  intro j t hjt
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [doubleHomogeneous_evaluate,bidualEvaluation_evaluate,bidualEvaluation_evaluate]
  change (k*r).negOnePow • ((r*(j+k)).negOnePow •
      ((k*j).negOnePow • (f.val.comp z.val (add_comm k j)).v r t (by omega) x)) =
    (q*j).negOnePow • z.val.v q t (by omega) (f.val.v r q h x)
  rw [Cochain.comp_v _ _ (by omega) r q t h (by omega),smul_smul,smul_smul]
  have hs : (k*r).negOnePow * (r*(j+k)).negOnePow * (k*j).negOnePow = (q*j).negOnePow := by
    rw [← Int.negOnePow_add,← Int.negOnePow_add,
      show k*r+r*(j+k)+k*j=q*j+(k*r+k*r) by rw [← h]; ring,
      Int.negOnePow_add,Int.negOnePow_add,Int.units_mul_self,mul_one]
  rw [hs]
  rfl

end
end MaoLuKoszulPerfect
