import MaoLuKoszulBidual.BidualEvaluationCochains

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

theorem bidualValueCochain_d (M : Bimod A B) (N : LeftModule A)
    (r : ℤ) (x : N.X.X r) :
    δ r (r+1) (bidualValueCochain M N r x) =
      bidualValueCochain M N (r+1) (N.X.d r (r+1) x) := by
  ext j q h z
  rw [δ_v r (r+1) rfl _ j q h (j+r) (j+1) (by omega) rfl]
  change (leftUnderlying M).X.d (j+r) q ((r*j).negOnePow • z.val.v r (j+r) (by omega) x) +
      ((r+1).negOnePow • ((r*(j+1)).negOnePow •
        (δ j (j+1) z.val).v r q (by omega) x) : (leftUnderlying M).X.X q) =
    ((r+1)*j).negOnePow • z.val.v (r+1) q (by omega) (N.X.d r (r+1) x)
  rw [module_map_units,smul_smul,
    δ_v j (j+1) rfl z.val r q (by omega) (j+r) (r+1) (by omega) rfl]
  change (r*j).negOnePow • (leftUnderlying M).X.d (j+r) q (z.val.v r (j+r) (by omega) x) +
      ((r+1).negOnePow * (r*(j+1)).negOnePow) •
        ((leftUnderlying M).X.d (j+r) q (z.val.v r (j+r) (by omega) x) +
          (j+1).negOnePow • z.val.v (r+1) q (by omega) (N.X.d r (r+1) x)) =
    ((r+1)*j).negOnePow • z.val.v (r+1) q (by omega) (N.X.d r (r+1) x)
  have hβ : (r+1).negOnePow * (r*(j+1)).negOnePow = -(r*j).negOnePow := by
    rw [← Int.negOnePow_add,show r+1+r*(j+1)=r*j+(2*r+1) by ring,
      Int.negOnePow_add,Int.negOnePow_two_mul_add_one,mul_neg,mul_one]
  have hγ : (r*j).negOnePow * j.negOnePow = ((r+1)*j).negOnePow := by
    rw [← Int.negOnePow_add]
    congr 1
    ring
  rw [hβ,Units.neg_smul,smul_add,smul_smul,Int.negOnePow_succ,
    mul_neg,Units.neg_smul,hγ]
  abel

def bidualValueLinear (M : Bimod A B) (N : LeftModule A) (r : ℤ) :
    N.X.X r →ₗ[R] (strictDoubleHomModule M N).X.X r where
  toFun := bidualValue M N r
  map_add' x y := by
    apply Subtype.ext
    apply Cochain.ext
    intro j q h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (r*j).negOnePow • z.val.v r q (by omega) (x+y) =
      (r*j).negOnePow • z.val.v r q (by omega) x +
        (r*j).negOnePow • z.val.v r q (by omega) y
    rw [map_add,smul_add]
  map_smul' c x := by
    apply Subtype.ext
    apply Cochain.ext
    intro j q h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (r*j).negOnePow • z.val.v r q (by omega) (c • x) =
      c • ((r*j).negOnePow • z.val.v r q (by omega) x)
    rw [map_smul,smul_comm]

def bidualEvaluationChain (M : Bimod A B) (N : LeftModule A) :
    N.X ⟶ (strictDoubleHomModule M N).X where
  f r := ModuleCat.ofHom (bidualValueLinear M N r)
  comm' r q h := by
    have hq : q=r+1 := h.symm
    subst q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact bidualValueCochain_d M N r x

end
end MaoLuKoszulBidual
