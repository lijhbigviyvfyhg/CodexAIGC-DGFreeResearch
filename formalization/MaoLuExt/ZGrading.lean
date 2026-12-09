import MaoLuResolution
import Mathlib.Algebra.Ring.NegOnePow

namespace MaoLuExt
open MaoLuDG MaoLuResolution CategoryTheory
noncomputable section
variable {R : Type} [CommRing R]

/-- The actual word-length grading, extended by zero to negative integers. -/
def ZDegree (q : ℤ) (a : A R) : Prop := InDegree q.toNat a ∧ (q < 0 → a = 0)

theorem zDegree_nat (q : ℕ) (a : A R) : ZDegree (q : ℤ) a ↔ InDegree q a := by
  simp [ZDegree]

theorem zDegree_zero (q : ℤ) : ZDegree q (0 : A R) := ⟨inDegree_zero _,fun _ => rfl⟩
theorem zDegree_add {q : ℤ} {a b : A R} (ha : ZDegree q a) (hb : ZDegree q b) : ZDegree q (a+b) :=
  ⟨inDegree_add ha.1 hb.1,by intro h; rw [ha.2 h,hb.2 h,add_zero]⟩
theorem zDegree_smul (r : R) {q : ℤ} {a : A R} (ha : ZDegree q a) : ZDegree q (r • a) :=
  ⟨inDegree_smul r ha.1,by intro h; rw [ha.2 h,smul_zero]⟩

def zAlgPiece (R : Type) [CommRing R] (q : ℤ) : Submodule R (A R) where
  carrier := ZDegree q
  zero_mem' := zDegree_zero q
  add_mem' := zDegree_add
  smul_mem' r _ := zDegree_smul r

theorem zDegree_mul {p q : ℤ} {a b : A R} (ha : ZDegree p a) (hb : ZDegree q b) : ZDegree (p+q) (a*b) := by
  by_cases hp : p < 0
  · rw [ha.2 hp,zero_mul]; exact zDegree_zero _
  by_cases hq : q < 0
  · rw [hb.2 hq,mul_zero]; exact zDegree_zero _
  have h : (p+q).toNat=p.toNat+q.toNat := by omega
  exact ⟨h ▸ inDegree_mul ha.1 hb.1,by omega⟩

theorem zDegree_d (D : DGData R) {q : ℤ} {a : A R} (ha : ZDegree q a) : ZDegree (q+1) (D.d a) := by
  by_cases hq : q < 0
  · rw [ha.2 hq,map_zero]; exact zDegree_zero _
  have h : (q+1).toNat=q.toNat+1 := by omega
  exact ⟨h ▸ D.degree ha.1,by omega⟩

theorem sign_zDegree {q : ℤ} {a : A R} (ha : ZDegree q a) : signMap R a=q.negOnePow • a := by
  by_cases hq : q < 0
  · rw [ha.2 hq]; simp
  have hn : (q.toNat : ℤ)=q := by omega
  have hs (n : ℕ) : (n : ℤ).negOnePow • a=(-1 : R)^n • a := by
    obtain ⟨k,h | h⟩ := Nat.even_or_odd' n
    · rw [h]; simp [pow_mul,Int.negOnePow_two_mul]
    · rw [h]; simp [pow_add,pow_mul,Int.negOnePow_two_mul_add_one]
  rw [signMap_inDegree ha.1,← hs q.toNat,hn]

def ZVectorDegree {n : ℕ} (q : ℤ) (v : F R n) : Prop := ∀ i, ZDegree q (v i)
def zVectorPiece (R : Type) [CommRing R] (n : ℕ) (q : ℤ) : Submodule R (F R n) where
  carrier := ZVectorDegree q
  zero_mem' := fun _ => zDegree_zero q
  add_mem' hx hy i := zDegree_add (hx i) (hy i)
  smul_mem' r _ hx i := zDegree_smul r (hx i)

theorem zVector_nat {n q : ℕ} {v : F R n} : ZVectorDegree (q : ℤ) v ↔ VectorDegree q v := by
  simp only [ZVectorDegree,VectorDegree,zDegree_nat]
theorem zVector_negative {n : ℕ} {q : ℤ} (hq : q < 0) {v : F R n} (hv : ZVectorDegree q v) : v=0 := by
  funext i; exact (hv i).2 hq
theorem zVector_delta {D : DGData R} {n : ℕ} (S : FiniteSemiFree D n)
    {q : ℤ} {v : F R n} (hv : ZVectorDegree q v) : ZVectorDegree (q+1) (S.delta v) := by
  by_cases hq : q < 0
  · rw [zVector_negative hq hv,map_zero]; exact (zVectorPiece R n (q+1)).zero_mem
  have h : (q+1).toNat=q.toNat+1 := by omega
  intro i
  exact ⟨h ▸ S.degree (fun i => (hv i).1) i,by omega⟩

theorem zVector_smul {n : ℕ} {p q : ℤ} {a : A R} {v : F R n}
    (ha : ZDegree p a) (hv : ZVectorDegree q v) : ZVectorDegree (p+q) (a • v) :=
  fun i => zDegree_mul ha (hv i)

theorem zVector_basis {n : ℕ} (i : Fin n) : ZVectorDegree 0 (Pi.single i (1 : A R)) := by
  exact zVector_nat.mpr (basis_degree i)

end
end MaoLuExt
