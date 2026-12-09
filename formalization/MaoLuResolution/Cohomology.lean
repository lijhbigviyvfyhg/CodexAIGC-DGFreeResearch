import MaoLuResolution.Resolution1
import MaoLuResolution.Resolution2
import MaoLuResolution.Grading

namespace MaoLuResolution
open MaoLuDG
noncomputable section
variable {R : Type} [CommRing R]

theorem scalar_gen_zero {a : A R} (ha : InDegree 0 a) (h : a*gen R 2=0) : a=0 := by
  have hc : wordCoeff [2] (a*gen R 2)=0 := by rw [h,map_zero]
  rw [degree_zero_scalar ha] at hc
  change wordCoeff [2] ((wordCoeff [] a) • gen R 2)=0 at hc
  have hr : wordCoeff [] a=0 := by simpa [wordCoeff_gen] using hc
  rw [degree_zero_scalar ha,hr,map_zero]

def scalarVector {n : ℕ} (i : Fin n) : R →ₗ[R] F R n where
  toFun r := cell i (algebraMap R (A R) r)
  map_add' r s := by rw [map_add,map_add]
  map_smul' r s := by
    change cell i (algebraMap R (A R) (r*s))=r • cell i (algebraMap R (A R) s)
    rw [← map_smul]
    congr 1
    simp [Algebra.smul_def]

theorem scalarVector_degree {n : ℕ} (i : Fin n) (r : R) : VectorDegree 0 (scalarVector i r) :=
  cell_degree i (inDegree_scalar r)

@[simp] theorem augF_scalarVector {n : ℕ} (i : Fin n) (r : R) : augF i (scalarVector i r)=r := by
  simp [augF,scalarVector,cell]

theorem zero_cycles1 (x : F R 3) (hx : VectorDegree 0 x) (hd : df1 R x=0) :
    x=scalarVector 0 (augF 0 x) := by
  have hd0 (i : Fin 3) : d1 R (x i)=0 := by rw [degree_zero_scalar (hx i)]; simp
  have h2 : x 2=0 := scalar_gen_zero (hx 2) (by simpa [df1,hd0,sign_even (m:=0) (hx 2)] using congrFun hd 1)
  have h1 : x 1=0 := scalar_gen_zero (hx 1) (by
    simpa [df1,hd0,h2,sign_even (m:=0) (hx 1)] using congrFun hd 0)
  funext i
  fin_cases i
  · simpa [scalarVector,cell,augF,augmentation_eq_coeff] using degree_zero_scalar (hx 0)
  · simp [scalarVector,cell,h1]
  · simp [scalarVector,cell,h2]

theorem zero_cycles2 (x : F R 4) (hx : VectorDegree 0 x) (hd : df2 R x=0) :
    x=scalarVector 0 (augF 0 x) := by
  have hd0 (i : Fin 4) : d2 R (x i)=0 := by rw [degree_zero_scalar (hx i)]; simp
  have h3 : x 3=0 := scalar_gen_zero (hx 3) (by simpa [df2,hd0,sign_even (m:=0) (hx 3)] using congrFun hd 2)
  have h2 : x 2=0 := scalar_gen_zero (hx 2) (by
    simpa [df2,hd0,h3,sign_even (m:=0) (hx 2)] using congrFun hd 1)
  have h1 : x 1=0 := scalar_gen_zero (hx 1) (by
    simpa [df2,hd0,h3,h2,sign_even (m:=0) (hx 1)] using congrFun hd 0)
  funext i
  fin_cases i
  · simpa [scalarVector,cell,augF,augmentation_eq_coeff] using degree_zero_scalar (hx 0)
  · simp [scalarVector,cell,h1]
  · simp [scalarVector,cell,h2]
  · simp [scalarVector,cell,h3]

theorem positive_cycles1 {q : ℕ} (hq : 0<q) (x : F R 3) (hx : VectorDegree q x) (hd : df1 R x=0) :
    ∃ v : F R 3, VectorDegree (q-1) v ∧ df1 R v=x := by
  by_cases hp : q%2=0
  · have hn : q=2*((q/2-1)+1) := by omega
    obtain ⟨v,hv,he⟩:=resolution1_even (q/2-1) x (hn ▸ hx) hd
    exact ⟨v,by convert hv using 1 <;> omega,he⟩
  · have hn : q=2*(q/2)+1 := by omega
    obtain ⟨v,hv,he⟩:=resolution1_odd (q/2) x (hn ▸ hx) hd
    exact ⟨v,by convert hv using 1 <;> omega,he⟩

theorem positive_cycles2 {q : ℕ} (hq : 0<q) (x : F R 4) (hx : VectorDegree q x) (hd : df2 R x=0) :
    ∃ v : F R 4, VectorDegree (q-1) v ∧ df2 R v=x := by
  by_cases hp : q%2=0
  · have hn : q=2*((q/2-1)+1) := by omega
    obtain ⟨v,hv,he⟩:=resolution2_even (q/2-1) x (hn ▸ hx) hd
    exact ⟨v,by convert hv using 1 <;> omega,he⟩
  · have hn : q=2*(q/2)+1 := by omega
    obtain ⟨v,hv,he⟩:=resolution2_odd (q/2) x (hn ▸ hx) hd
    exact ⟨v,by convert hv using 1 <;> omega,he⟩

theorem all_cycles_normal {n : ℕ} {D : DGData R} (S : FiniteSemiFree D n) (i : Fin n)
    (hzero : ∀ x, VectorDegree 0 x → S.delta x=0 → x=scalarVector i (augF i x))
    (hpos : ∀ q, 0<q → ∀ x, VectorDegree q x → S.delta x=0 → ∃ v, VectorDegree (q-1) v ∧ S.delta v=x)
    (x : F R n) (hd : S.delta x=0) : ∃ r : R, ∃ v : F R n, x=scalarVector i r+S.delta v := by
  refine homogeneous_cycle_induction S (P:=fun x => ∃ r : R, ∃ v : F R n, x=scalarVector i r+S.delta v)
    ⟨0,0,by simp⟩ ?_ ?_ hd
  · intro q x hx hdx
    cases q with
    | zero => exact ⟨augF i x,0,by simpa using hzero x hx hdx⟩
    | succ q =>
      obtain ⟨v,_,hv⟩:=hpos (q+1) (by omega) x hx hdx
      exact ⟨0,v,by simpa using hv.symm⟩
  · rintro x y ⟨r,v,hv⟩ ⟨s,w,hw⟩
    refine ⟨r+s,v+w,?_⟩
    rw [map_add,map_add,hv,hw]
    abel

theorem all_cycles1 (x : F R 3) (hd : df1 R x=0) : ∃ r : R, ∃ v : F R 3, x=scalarVector 0 r+df1 R v :=
  all_cycles_normal (semiFree1 R) 0 zero_cycles1 (fun _ h => positive_cycles1 h) x hd

theorem all_cycles2 (x : F R 4) (hd : df2 R x=0) : ∃ r : R, ∃ v : F R 4, x=scalarVector 0 r+df2 R v :=
  all_cycles_normal (semiFree2 R) 0 zero_cycles2 (fun _ h => positive_cycles2 h) x hd

end
end MaoLuResolution
