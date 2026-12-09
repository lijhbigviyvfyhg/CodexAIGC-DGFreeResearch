import MaoLuLocalPicard
import MaoLuInvariants.Coordinates
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Coalgebra.Basic

namespace MaoLuKoszulCoalgebras
open Module MaoLuExt MaoLuInvariants
open scoped TensorProduct
noncomputable section
variable (k : Type) [Field k]

/-- The actual linear dual of the actual truncated Ext algebra. -/
abbrev DualTruncated (n : ℕ) := Module.Dual k (Truncated k n)

def dualTruncatedBasis (n : ℕ) : Basis (Fin n) k (DualTruncated k n) :=
  (truncatedBasis k n).dualBasis

theorem dualTruncatedBasis_eq_coord (n : ℕ) (i : Fin n) :
    dualTruncatedBasis k n i=coord i := by
  apply (truncatedBasis k n).ext
  intro j
  simp [dualTruncatedBasis,Basis.coe_dualBasis,coord_basis,Finsupp.single_apply]

def dualTruncatedComul (n : ℕ) : DualTruncated k n→ₗ[k]DualTruncated k n⊗[k]DualTruncated k n :=
  (dualTruncatedBasis k n).constr k (fun r =>
    ∑ i : Fin n, ∑ j : Fin n,
      if i.val+j.val=r.val then dualTruncatedBasis k n i⊗ₜ[k]dualTruncatedBasis k n j else 0)

def dualTruncatedCounit (n : ℕ) : DualTruncated k n→ₗ[k]k where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dualTruncatedComul_basis (n : ℕ) (r : Fin n) :
    dualTruncatedComul k n (dualTruncatedBasis k n r)=
      ∑ i : Fin n, ∑ j : Fin n,
        if i.val+j.val=r.val then dualTruncatedBasis k n i⊗ₜ[k]dualTruncatedBasis k n j else 0 := by
  simp [dualTruncatedComul]

theorem dualTruncatedCounit_basis (n : ℕ) (r : Fin n) :
    dualTruncatedCounit k n (dualTruncatedBasis k n r)=if r.val=0 then 1 else 0 := by
  change (dualTruncatedBasis k n r) 1=_
  rw [dualTruncatedBasis_eq_coord]
  exact coord_one r

def dualTruncatedCoalgebraStruct (n : ℕ) : CoalgebraStruct k (DualTruncated k n) where
  comul := dualTruncatedComul k n
  counit := dualTruncatedCounit k n

theorem comul3_zero : dualTruncatedComul k 3 (dualTruncatedBasis k 3 0)=
    dualTruncatedBasis k 3 0⊗ₜ[k]dualTruncatedBasis k 3 0 := by
  simp [dualTruncatedComul_basis,Fin.sum_univ_succ]

theorem comul3_one : dualTruncatedComul k 3 (dualTruncatedBasis k 3 1)=
    dualTruncatedBasis k 3 0⊗ₜ[k]dualTruncatedBasis k 3 1+
      dualTruncatedBasis k 3 1⊗ₜ[k]dualTruncatedBasis k 3 0 := by
  simp [dualTruncatedComul_basis,Fin.sum_univ_succ]

theorem comul3_two : dualTruncatedComul k 3 (dualTruncatedBasis k 3 2)=
    dualTruncatedBasis k 3 0⊗ₜ[k]dualTruncatedBasis k 3 2+
      dualTruncatedBasis k 3 1⊗ₜ[k]dualTruncatedBasis k 3 1+
        dualTruncatedBasis k 3 2⊗ₜ[k]dualTruncatedBasis k 3 0 := by
  simp [dualTruncatedComul_basis,Fin.sum_univ_succ,add_assoc]

theorem comul4_zero : dualTruncatedComul k 4 (dualTruncatedBasis k 4 0)=
    dualTruncatedBasis k 4 0⊗ₜ[k]dualTruncatedBasis k 4 0 := by
  simp [dualTruncatedComul_basis,Fin.sum_univ_succ]

theorem comul4_one : dualTruncatedComul k 4 (dualTruncatedBasis k 4 1)=
    dualTruncatedBasis k 4 0⊗ₜ[k]dualTruncatedBasis k 4 1+
      dualTruncatedBasis k 4 1⊗ₜ[k]dualTruncatedBasis k 4 0 := by
  simp [dualTruncatedComul_basis,Fin.sum_univ_succ]

theorem comul4_two : dualTruncatedComul k 4 (dualTruncatedBasis k 4 2)=
    dualTruncatedBasis k 4 0⊗ₜ[k]dualTruncatedBasis k 4 2+
      dualTruncatedBasis k 4 1⊗ₜ[k]dualTruncatedBasis k 4 1+
        dualTruncatedBasis k 4 2⊗ₜ[k]dualTruncatedBasis k 4 0 := by
  simp [dualTruncatedComul_basis,Fin.sum_univ_succ,add_assoc]

theorem comul4_three : dualTruncatedComul k 4 (dualTruncatedBasis k 4 3)=
    dualTruncatedBasis k 4 0⊗ₜ[k]dualTruncatedBasis k 4 3+
      dualTruncatedBasis k 4 1⊗ₜ[k]dualTruncatedBasis k 4 2+
        dualTruncatedBasis k 4 2⊗ₜ[k]dualTruncatedBasis k 4 1+
          dualTruncatedBasis k 4 3⊗ₜ[k]dualTruncatedBasis k 4 0 := by
  simp [dualTruncatedComul_basis,Fin.sum_univ_succ,add_assoc]

end
end MaoLuKoszulCoalgebras
