import MaoLuExt.PolynomialEnd

namespace MaoLuInvariants
open MaoLuExt Polynomial Module
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}

abbrev root (R : Type) [CommRing R] (n : ℕ) : Truncated R n :=
  AdjoinRoot.root ((X : R[X])^n)

def coord (j : Fin n) : Truncated R n →ₗ[R] R :=
  (LinearMap.proj j).comp (truncatedBasis R n).equivFun.toLinearMap

theorem root_nilpotent : (root R n)^n=0 := by
  simpa using AdjoinRoot.eval₂_root ((X : R[X])^n)

theorem root_pow_zero {m : ℕ} (h : n≤m) : (root R n)^m=0 :=
  pow_eq_zero_of_le h root_nilpotent

@[simp] theorem coord_basis (j i : Fin n) :
    coord j (truncatedBasis R n i)=if i=j then 1 else 0 := by
  simp [coord,eq_comm]

theorem coord_pow (j : Fin n) (m : ℕ) :
    coord j ((root R n)^m)=if m=j.val then 1 else 0 := by
  by_cases h : m<n
  · let i : Fin n := ⟨m,h⟩
    have he : (root R n)^m=truncatedBasis R n i := (truncatedBasis_apply i).symm
    rw [he,coord_basis]
    simp only [Fin.ext_iff]
    rfl
  · rw [root_pow_zero (by omega),map_zero,if_neg (by omega)]

theorem expand (x : Truncated R n) :
    x=∑ j : Fin n, coord j x • (root R n)^j.val := by
  simpa only [coord,LinearMap.comp_apply,LinearMap.proj_apply,LinearEquiv.coe_coe,
    truncatedBasis_apply] using ((truncatedBasis R n).sum_repr x).symm

theorem coord_mul (j : Fin n) (x y : Truncated R n) :
    coord j (x*y)=∑ a : Fin n, ∑ b : Fin n,
      coord a x * coord b y * (if a.val+b.val=j.val then 1 else 0) := by
  conv_lhs => rw [expand x,expand y]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_smul_comm,map_sum,map_smul,
    ← pow_add,coord_pow,smul_eq_mul]
  exact Finset.sum_comm

theorem coord_one (j : Fin n) : coord j (1 : Truncated R n)=if j.val=0 then 1 else 0 := by
  simpa only [pow_zero,eq_comm] using (coord_pow (R:=R) j 0)

@[simp] theorem coord_root (j : Fin n) : coord j (root R n)=if j.val=1 then 1 else 0 := by
  simpa only [pow_one,eq_comm] using (coord_pow (R:=R) j 1)

theorem coord_scalar (j : Fin n) (r : R) :
    coord j (algebraMap R (Truncated R n) r)=r*(if j.val=0 then 1 else 0) := by
  rw [Algebra.algebraMap_eq_smul_one,map_smul,coord_one,smul_eq_mul]

theorem coord_ext {x y : Truncated R n} (h : ∀ j, coord j x=coord j y) : x=y :=
  (truncatedBasis R n).equivFun.injective (funext h)

theorem hom_ext {S : Type*} [Semiring S] [Algebra R S]
    {f g : Truncated R n →ₐ[R] S} (h : f (root R n)=g (root R n)) : f=g := by
  apply AlgHom.toLinearMap_injective
  apply (truncatedBasis R n).ext
  intro j
  simp only [AlgHom.toLinearMap_apply,truncatedBasis_apply,map_pow,h]

end
end MaoLuInvariants
