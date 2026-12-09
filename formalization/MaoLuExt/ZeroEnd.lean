import MaoLuExt.ZGrading
import Mathlib.Algebra.Module.LinearMap.End

namespace MaoLuExt
open MaoLuDG MaoLuResolution
noncomputable section
variable {R : Type} [CommRing R] {D : DGData R} {n : ℕ}

/-- Degree-zero A-linear chain endomorphisms, with multiplication by actual composition. -/
def zeroEnd (S : FiniteSemiFree D n) : Subalgebra R (Module.End (A R) (F R n)) where
  carrier := {f | (∀ q v, ZVectorDegree q v → ZVectorDegree q (f v)) ∧
    ∀ v, S.delta (f v)=f (S.delta v)}
  zero_mem' := ⟨fun q _ _ => (zVectorPiece R n q).zero_mem,by simp⟩
  one_mem' := ⟨fun _ _ h => h,fun _ => rfl⟩
  add_mem' hf hg := ⟨fun q v hv => (zVectorPiece R n q).add_mem (hf.1 q v hv) (hg.1 q v hv),by
    intro v; simp only [LinearMap.add_apply,map_add,hf.2,hg.2]⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨fun q v hv => hf.1 q _ (hg.1 q v hv),fun v =>
      (hf.2 (g v)).trans (congrArg f (hg.2 v))⟩
  algebraMap_mem' r := ⟨fun q v hv => fun i => zDegree_smul r (hv i),by
    intro v; change S.delta (r • v)=r • S.delta v; exact map_smul _ _ _⟩

def endAugmentation (S : FiniteSemiFree D n) (i : Fin n) : zeroEnd S →ₗ[R] (Fin n → R) where
  toFun f j := augF i (f.val (Pi.single j 1))
  map_add' f g := by funext j; exact (augF i).map_add _ _
  map_smul' r f := by funext j; exact (augF i).map_smul r _

theorem aLinear_cell (f : Module.End (A R) (F R n)) (j : Fin n) (a : A R) :
    f (cell j a)=a • f (Pi.single j 1) := by
  have hc : cell j a=a • Pi.single j (1 : A R) := by
    funext i; by_cases h : j=i <;> simp [cell,Pi.single_apply,h,Pi.smul_apply,smul_eq_mul]
  rw [hc,map_smul]

theorem aLinear_basis_ext {f g : Module.End (A R) (F R n)}
    (h : ∀ j, f (Pi.single j 1)=g (Pi.single j 1)) : f=g := by
  apply LinearMap.ext
  intro v
  rw [← cell_sum v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [aLinear_cell,aLinear_cell,h j]

/-- Finite triangular induction: no unproved comparison or Ext hypothesis is used. -/
theorem endAugmentation_injective (S : FiniteSemiFree D n) (i : Fin n)
    (hz : ∀ v, VectorDegree 0 v → S.delta v=0 → v=scalarVector i (augF i v)) :
    Function.Injective (endAugmentation S i) := by
  suffices hker : ∀ f : zeroEnd S, endAugmentation S i f=0 → f=0 by
    intro f g h
    have he := hker (f-g) (by
      funext j
      change augF i (f.val (Pi.single j 1)-g.val (Pi.single j 1))=0
      exact ((augF (R:=R) i).map_sub (f.val (Pi.single j 1)) (g.val (Pi.single j 1))).trans
        (sub_eq_zero.mpr (congrFun h j)))
    exact sub_eq_zero.mp he
  intro f hf
  apply Subtype.ext
  apply aLinear_basis_ext
  intro j
  change f.val (Pi.single j 1)=0
  have hj : ∀ k : ℕ, ∀ j : Fin n, j.val=k → f.val (Pi.single j 1)=0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro j hj
      have hdf : f.val (S.delta (Pi.single j 1))=0 := by
        rw [← cell_sum (S.delta (Pi.single j 1)),map_sum]
        apply Finset.sum_eq_zero
        intro l _
        rw [aLinear_cell]
        by_cases hl : l.val<k
        · rw [ih l.val hl l rfl,smul_zero]
        · have hc := S.lower j l (by omega)
          rw [hc,zero_smul]
      have hcl : S.delta (f.val (Pi.single j 1))=0 := (f.property.2 _).trans hdf
      have hdeg : VectorDegree 0 (f.val (Pi.single j 1)) :=
        zVector_nat.mp (f.property.1 0 _ (zVector_basis j))
      rw [hz _ hdeg hcl]
      have ha : augF i (f.val (Pi.single j 1))=0 := congrFun hf j
      rw [ha,map_zero]
  exact hj j.val j rfl

def shift (R : Type) [CommRing R] (n : ℕ) : Module.End (A R) (F R n) where
  toFun v i := if h : i.val+1<n then v ⟨i.val+1,h⟩ else 0
  map_add' v w := by funext i; dsimp; split <;> simp_all
  map_smul' a v := by funext i; dsimp; split <;> simp_all

theorem shift_degree (n : ℕ) (q : ℤ) (v : F R n) (hv : ZVectorDegree q v) :
    ZVectorDegree q (shift R n v) := by
  intro i
  dsimp [shift]
  split
  · exact hv _
  · exact zDegree_zero q

theorem shift_df1 (v : F R 3) : df1 R (shift R 3 v)=shift R 3 (df1 R v) := by
  funext i
  fin_cases i <;> simp [shift,df1]

theorem shift_df2 (v : F R 4) : df2 R (shift R 4 v)=shift R 4 (df2 R v) := by
  funext i
  fin_cases i <;> simp [shift,df2]

def shift1 (R : Type) [CommRing R] : zeroEnd (semiFree1 R) :=
  ⟨shift R 3,⟨shift_degree 3,shift_df1⟩⟩
def shift2 (R : Type) [CommRing R] : zeroEnd (semiFree2 R) :=
  ⟨shift R 4,⟨shift_degree 4,shift_df2⟩⟩

theorem shift_pow (k : ℕ) (v : F R n) (i : Fin n) :
    ((shift R n)^k) v i=if h : i.val+k<n then v ⟨i.val+k,h⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change shift R n (((shift R n)^k) v) i=_
    change (if h : i.val+1<n then ((shift R n)^k) v ⟨i.val+1,h⟩ else 0)=_
    by_cases hi : i.val+1<n
    · rw [dif_pos hi,ih]
      simp only [show i.val+1+k=i.val+(k+1) by omega]
    · rw [dif_neg hi,dif_neg (by omega)]

theorem shift_nilpotent (n : ℕ) : (shift R n)^n=0 := by
  apply LinearMap.ext
  intro v
  funext i
  rw [shift_pow,dif_neg (by omega)]
  rfl

@[simp] theorem shift1_cube : (shift1 R)^3=0 := Subtype.ext (shift_nilpotent 3)
@[simp] theorem shift2_fourth : (shift2 R)^4=0 := Subtype.ext (shift_nilpotent 4)

end
end MaoLuExt
