import MaoLuTensorShift
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.LocalRing.Module

namespace MaoLuRetracts
open CategoryTheory CategoryTheory.Limits HomologicalComplex Module
open MaoLuLocalTilting
noncomputable section
variable {S M N P : Type} [CommRing S]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  [AddCommGroup P] [Module S P]
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

/-- Coordinate membership in an actual ideal, for all elements. -/
def CoefficientsIn (b : Basis κ S N) (f : M →ₗ[S] N) (I : Ideal S) : Prop :=
  ∀ x j, basisCoordinate b j (f x) ∈ I

theorem coefficientsIn_linear_comp (a : Basis ι S M) (b : Basis κ S N)
    (f : M →ₗ[S] N) (I : Ideal S)
    {x : M} (hx : ∀ j, basisCoordinate a j x ∈ I) :
    ∀ l, basisCoordinate b l (f x) ∈ I := by
  classical
  intro l
  have he : x=∑ j, basisCoordinate a j x • a j := by
    simpa only [basisCoordinate, LinearMap.comp_apply, LinearMap.proj_apply] using (a.sum_repr x).symm
  rw [he, map_sum, map_sum]
  apply I.sum_mem
  intro j _
  rw [f.map_smul, (basisCoordinate b l).map_smul]
  exact I.mul_mem_right _ (hx j)

theorem coefficientsIn_comp (a : Basis κ S N) (b : Basis ν S P)
    (f : M →ₗ[S] N) (g : N →ₗ[S] P) (I J : Ideal S)
    (hf : CoefficientsIn a f I) (hg : CoefficientsIn b g J) :
    CoefficientsIn b (g.comp f) (I*J) := by
  classical
  intro x l
  have he : f x=∑ j, basisCoordinate a j (f x) • a j := by
    simpa only [basisCoordinate, LinearMap.comp_apply, LinearMap.proj_apply] using (a.sum_repr (f x)).symm
  change basisCoordinate b l (g (f x)) ∈ I*J
  rw [he, map_sum, map_sum]
  apply (I*J).sum_mem
  intro j _
  rw [g.map_smul, (basisCoordinate b l).map_smul]
  exact Ideal.mul_mem_mul (hf x j) (hg (a j) l)

theorem coefficientsIn_pow (b : Basis ι S M) (f : Module.End S M) (I : Ideal S)
    (hf : CoefficientsIn b f I) (n : ℕ) : CoefficientsIn b (f^n) (I^n) := by
  induction n with
  | zero => intro x j; simp
  | succ n ih =>
    simpa only [pow_succ, mul_comm (I^n) I] using coefficientsIn_comp b b f (f^n) I (I^n) hf ih

theorem linear_nilpotent_of_coefficients (b : Basis ι S M) (f : Module.End S M) (I : Ideal S)
    (hf : CoefficientsIn b f I) (n : ℕ) (hI : I^n=⊥) : f^n=0 := by
  apply LinearMap.ext
  intro x
  apply basisCoordinate_ext b
  intro j
  have h := coefficientsIn_pow b f I hf n x j
  rw [hI, Ideal.mem_bot] at h
  simpa only [LinearMap.zero_apply,map_zero] using h

end
end MaoLuRetracts
