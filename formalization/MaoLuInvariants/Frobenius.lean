import MaoLuInvariants.Truncated
import MaoLuExt.DerivedRing
import Mathlib.LinearAlgebra.BilinearForm.Properties

namespace MaoLuInvariants
universe u v w
open MaoLuExt MaoLuDG Polynomial Module
noncomputable section

section Pairing
variable {R : Type u} {E : Type v} [CommRing R] [Ring E] [Algebra R E]

/-- The multiplication pairing associated with a linear trace functional. -/
def tracePairing (τ : E →ₗ[R] R) : LinearMap.BilinForm R E where
  toFun x :=
    { toFun := fun y => τ (x*y)
      map_add' := by intro y z; simp [mul_add]
      map_smul' := by intro r y; simp [mul_smul_comm] }
  map_add' x y := by ext z; simp [add_mul]
  map_smul' r x := by ext y; simp [smul_mul_assoc]

/-- Standard symmetric Frobenius data: a trace whose multiplication pairing is
nondegenerate and symmetric. Finite dimensionality is checked separately for
the actual algebras below. No Calabi--Yau implication is part of this record. -/
structure SymmetricFrobeniusData where
  trace : E →ₗ[R] R
  cyclic : ∀ x y, trace (x*y)=trace (y*x)
  nondegenerate : (tracePairing trace).Nondegenerate

theorem SymmetricFrobeniusData.associative (S : SymmetricFrobeniusData (R:=R) (E:=E))
    (x y z : E) : tracePairing S.trace (x*y) z=tracePairing S.trace x (y*z) := by
  change S.trace ((x*y)*z)=S.trace (x*(y*z))
  rw [mul_assoc]

theorem SymmetricFrobeniusData.right_nondegenerate
    (S : SymmetricFrobeniusData (R:=R) (E:=E)) (y : E)
    (h : ∀ x, tracePairing S.trace x y=0) : y=0 := by
  apply S.nondegenerate y
  intro x
  change S.trace (y*x)=0
  rw [S.cyclic]
  exact h x

def SymmetricFrobeniusData.transport {F : Type w} [Ring F] [Algebra R F]
    (S : SymmetricFrobeniusData (R:=R) (E:=E)) (e : E ≃ₐ[R] F) :
    SymmetricFrobeniusData (R:=R) (E:=F) where
  trace := S.trace.comp e.symm.toLinearMap
  cyclic x y := by simpa only [LinearMap.comp_apply,AlgEquiv.toLinearMap_apply,map_mul] using S.cyclic (e.symm x) (e.symm y)
  nondegenerate x hx := by
    have h : e.symm x=0 := S.nondegenerate (e.symm x) (by
      intro y
      have hh := hx (e y)
      change S.trace (e.symm (x*e y))=0 at hh
      simpa only [map_mul,AlgEquiv.symm_apply_apply] using hh)
    exact e.symm.map_eq_zero_iff.mp h

end Pairing

section Truncated
variable {R : Type} [CommRing R] [Nontrivial R] {n : ℕ}

def topTrace (hn : 0<n) : Truncated R n →ₗ[R] R := coord ⟨n-1,by omega⟩

/-- The explicit anti-diagonal duality matrix for the power basis. -/
theorem topTrace_complement (hn : 0<n) (x : Truncated R n) (j : Fin n) :
    topTrace hn (x*(root R n)^(n-1-j.val))=coord j x := by
  conv_lhs => rw [expand x]
  simp only [topTrace,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,← pow_add,coord_pow,smul_eq_mul]
  have hh (i : Fin n) : i.val+(n-1-j.val)=n-1 ↔ i=j := by
    constructor
    · intro h; apply Fin.ext; omega
    · intro h; subst i; omega
  simp only [hh,ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero]
  simp

def truncatedFrobenius (hn : 0<n) : SymmetricFrobeniusData (R:=R) (E:=Truncated R n) where
  trace := topTrace hn
  cyclic x y := by rw [mul_comm]
  nondegenerate x hx := by
    apply coord_ext
    intro j
    rw [map_zero]
    exact (topTrace_complement hn x j).symm.trans (hx _)

theorem truncated_finite (R : Type) [CommRing R] [Nontrivial R] (n : ℕ) :
    Module.Finite R (Truncated R n) := Module.Finite.of_basis (truncatedBasis R n)

end Truncated

section Ext
variable (R : Type) [CommRing R] [Nontrivial R]

def extFrobenius1 : SymmetricFrobeniusData (R:=R) (E:=ExtZero (data1 R)) :=
  (truncatedFrobenius (R:=R) (by decide : 0<3)).transport (extPresentation1 R)

def extFrobenius2 : SymmetricFrobeniusData (R:=R) (E:=ExtZero (data2 R)) :=
  (truncatedFrobenius (R:=R) (by decide : 0<4)).transport (extPresentation2 R)

theorem ext_finite1 : Module.Finite R (ExtZero (data1 R)) :=
  Module.Finite.of_basis ((truncatedBasis R 3).map (extPresentation1 R).toLinearEquiv)

theorem ext_finite2 : Module.Finite R (ExtZero (data2 R)) :=
  Module.Finite.of_basis ((truncatedBasis R 4).map (extPresentation2 R).toLinearEquiv)

end Ext

section Dual
variable (k : Type) [Field k]

def extDuality1 : ExtZero (data1 k) ≃ₗ[k] Module.Dual k (ExtZero (data1 k)) := by
  letI := ext_finite1 k
  exact (tracePairing (extFrobenius1 k).trace).toDual (extFrobenius1 k).nondegenerate

def extDuality2 : ExtZero (data2 k) ≃ₗ[k] Module.Dual k (ExtZero (data2 k)) := by
  letI := ext_finite2 k
  exact (tracePairing (extFrobenius2 k).trace).toDual (extFrobenius2 k).nondegenerate

theorem extDuality1_apply (x y : ExtZero (data1 k)) :
    extDuality1 k x y=(extFrobenius1 k).trace (x*y) := rfl

theorem extDuality2_apply (x y : ExtZero (data2 k)) :
    extDuality2 k x y=(extFrobenius2 k).trace (x*y) := rfl

end Dual
end
end MaoLuInvariants
