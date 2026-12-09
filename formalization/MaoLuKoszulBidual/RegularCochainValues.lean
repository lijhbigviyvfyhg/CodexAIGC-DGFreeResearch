import MaoLuKoszulFunctors.RegularHomValues

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A : DGAlgebra.Algebra R}

theorem regularCochain_value (N : LeftModule A) {j r q : ℤ} (h : r+j=q)
    (z : aLinearCochains (regularModule A) N j) (a : A.X.X r) :
    z.val.v r q h a = (j*r).negOnePow • homogeneousAction N r j q h a (regularHomEvaluate N j z) := by
  have hz := Cochain.congr_v (z.property r (r+j) rfl a) 0 q (by omega)
  rw [Cochain.comp_v _ _ rfl 0 r q (by omega) h,Cochain.units_smul_v,
    Cochain.comp_v _ _ (by omega) 0 j q (by omega) (by omega)] at hz
  have he := congrArg (fun f : A.X.X 0 ⟶ N.X.X q => f (unitElem A)) hz
  change z.val.v r q h (mulElem A r 0 r (add_zero r) a (unitElem A)) =
    (j*r).negOnePow • homogeneousAction N r j q h a (regularHomEvaluate N j z) at he
  rw [mulElem_unit_right] at he
  exact he

theorem signed_regularCochain_value (N : LeftModule A) {j r q : ℤ} (h : r+j=q)
    (z : aLinearCochains (regularModule A) N j) (a : A.X.X r) :
    (r*j).negOnePow • z.val.v r q h a =
      homogeneousAction N r j q h a (regularHomEvaluate N j z) := by
  rw [regularCochain_value N h z a,smul_smul,mul_comm r j,Int.units_mul_self,one_smul]

end
end MaoLuKoszulBidual
