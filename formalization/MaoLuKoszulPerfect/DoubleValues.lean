import MaoLuKoszulPerfect.DoubleDGFunctor
import MaoLuKoszulAdjunction.CounitEvaluation

namespace MaoLuKoszulPerfect
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem doubleHomogeneous_component (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (f : aLinearCochains N N' k) (r q : ℤ) (h : r+k=q)
    (x : (strictDoubleHomModule M N).X.X r) :
    (doubleHomogeneous M f).val.v r q h x =
      (k*r).negOnePow • moduleCochainComp (homOpPrecompHomogeneous M f) x (by omega) := rfl

theorem doubleHomogeneous_evaluate (M : Bimod A B) {N N' : LeftModule A} {k : ℤ}
    (f : aLinearCochains N N' k) (r q : ℤ) (h : r+k=q)
    (x : (strictDoubleHomModule M N).X.X r) (j t : ℤ) (hjt : j+q=t)
    (z : aLinearCochains N' (leftUnderlying M) j) :
    ((doubleHomogeneous M f).val.v r q h x).val.v j t hjt z =
      (k*r).negOnePow • x.val.v (j+k) t (by omega)
        ((k*j).negOnePow • moduleCochainComp f z (by omega)) := by
  rw [doubleHomogeneous_component]
  change ((k*r).negOnePow • ((homOpPrecompHomogeneous M f).val.comp x.val (by omega))).v j t hjt z = _
  rw [Cochain.units_smul_v,Cochain.comp_v _ _ (by omega) j (j+k) t rfl (by omega)]
  rfl

end
end MaoLuKoszulPerfect
