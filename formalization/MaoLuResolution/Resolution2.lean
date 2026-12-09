import MaoLuResolution.RightNormal

namespace MaoLuResolution
open MaoLuDG
noncomputable section
variable {R : Type} [CommRing R]

theorem cp2_gen_degree (m : ℕ) (i : Fin 3) : InDegree (2*m+1) (cycle2 R^m*gen R i) :=
  inDegree_mul (cycle2_pow_degree m) (inDegree_gen i)

def kill2 (R : Type) [CommRing R] (m : ℕ) : F R 4 :=
  ![0,cycle2 R^m*gen R 1,cycle2 R^m*gen R 0,cycle2 R^m*gen R 2]

theorem kill2_degree (m : ℕ) : VectorDegree (2*m+1) (kill2 R m) := by
  intro i; fin_cases i
  · exact inDegree_zero _
  · exact cp2_gen_degree m 1
  · exact cp2_gen_degree m 0
  · exact cp2_gen_degree m 2

theorem df_kill2 (m : ℕ) : df2 R (kill2 R m)=![-cycle2 R^(m+1),0,0,0] := by
  have hh (i : Fin 3) : d2 R (cycle2 R^m*gen R i)=cycle2 R^m*d2 R (gen R i) := by
    rw [d2_even (cycle2_pow_degree m),cycle2_pow_closed,zero_mul,zero_add]
  funext i; fin_cases i <;>
    simp [df2,kill2,hh,sign_odd (cp2_gen_degree (R:=R) m 0),sign_odd (cp2_gen_degree (R:=R) m 1),
      sign_odd (cp2_gen_degree (R:=R) m 2),mul_add,add_mul,mul_assoc,neg_mul]
  all_goals simp [pow_succ,cycle2,mul_add,add_mul,mul_assoc]; abel

theorem resolution2_even (m : ℕ) (x : F R 4) (hx : VectorDegree (2*(m+1)) x) (hd : df2 R x=0) :
    ∃ v : F R 4, VectorDegree (2*m+1) v ∧ df2 R v=x := by
  have h3 : d2 R (x 3)=0 := congrFun hd 3
  have h2 : d2 R (x 2)+x 3*gen R 2=0 := by simpa [df2,sign_even (hx 3)] using congrFun hd 2
  have h1 : d2 R (x 1)+x 2*gen R 2+x 3*gen R 0=0 := by
    simpa [df2,sign_even (hx 2),sign_even (hx 3)] using congrFun hd 1
  have h0 : d2 R (x 0)+x 1*gen R 2+x 2*gen R 0+x 3*gen R 1=0 := by
    simpa [df2,sign_even (hx 1),sign_even (hx 2),sign_even (hx 3)] using congrFun hd 0
  have hd2 : d2 R (x 2)= -(x 3*gen R 2) := eq_neg_iff_add_eq_zero.mpr h2
  have hd1 : d2 R (x 1)= -(x 2*gen R 2+x 3*gen R 0) :=
    eq_neg_iff_add_eq_zero.mpr (by simpa only [add_assoc] using h1)
  have hd0 : d2 R (x 0)= -(x 1*gen R 2+x 2*gen R 0+x 3*gen R 1) :=
    eq_neg_iff_add_eq_zero.mpr (by simpa only [add_assoc] using h0)
  obtain ⟨r,b3,hb3,hform3⟩:=(normalize2_even_odd (R:=R) (m+1)).1 (x 3) (hx 3) h3
  have hb3' : InDegree (2*m+1) b3 := by convert hb3 using 1 <;> omega
  let y2 := x 2+b3*gen R 2
  have hy2 : InDegree (2*(m+1)) y2 :=
    inDegree_add (hx 2) (by convert inDegree_mul hb3' (inDegree_gen (R:=R) 2) using 1 <;> omega)
  have hy2d : d2 R y2= -(r • (cycle2 R^(m+1)*gen R 2)) := by
    dsimp [y2]
    rw [map_add,d2_odd hb3',d2_gen2,mul_zero,sub_zero,hd2,hform3]
    simp only [add_mul,smul_mul_assoc,neg_add_rev]; abel
  have hr : r=0 := right_odd_scalar_boundary2 (v:=-y2) (by rw [map_neg,hy2d,neg_neg])
  rw [hr,zero_smul,zero_add] at hform3
  obtain ⟨s,b2,hb2,hform2⟩:=(normalize2_even_odd (R:=R) (m+1)).1 y2 hy2
    (by rw [hy2d,hr,zero_smul,neg_zero])
  have hb2' : InDegree (2*m+1) b2 := by convert hb2 using 1 <;> omega
  have hb2d : d2 R b2=y2-s • cycle2 R^(m+1) := by rw [hform2]; abel
  let y1 := x 1+b3*gen R 0+b2*gen R 2
  have hy1 : InDegree (2*(m+1)) y1 :=
    inDegree_add (inDegree_add (hx 1)
      (by convert inDegree_mul hb3' (inDegree_gen (R:=R) 0) using 1 <;> omega))
      (by convert inDegree_mul hb2' (inDegree_gen (R:=R) 2) using 1 <;> omega)
  have hy1d : d2 R y1= -(s • (cycle2 R^(m+1)*gen R 2)) := by
    dsimp [y1]
    rw [map_add,map_add,d2_odd hb3',d2_odd hb2',d2_gen0,d2_gen2,mul_zero,sub_zero,hd1,← hform3,hb2d]
    dsimp [y2]
    simp only [add_mul,sub_mul,smul_mul_assoc,mul_assoc,neg_add_rev]; abel
  have hs : s=0 := right_odd_scalar_boundary2 (v:=-y1) (by rw [map_neg,hy1d,neg_neg])
  rw [hs,zero_smul,zero_add] at hform2
  have hv2 : x 2=d2 R b2-b3*gen R 2 := eq_sub_iff_add_eq.mpr hform2
  obtain ⟨t,b1,hb1,hform1⟩:=(normalize2_even_odd (R:=R) (m+1)).1 y1 hy1
    (by rw [hy1d,hs,zero_smul,neg_zero])
  have hb1' : InDegree (2*m+1) b1 := by convert hb1 using 1 <;> omega
  have hb1d : d2 R b1=y1-t • cycle2 R^(m+1) := by rw [hform1]; abel
  let y0 := x 0+b3*gen R 1+b2*gen R 0+b1*gen R 2
  have hy0 : InDegree (2*(m+1)) y0 :=
    inDegree_add (inDegree_add (inDegree_add (hx 0)
      (by convert inDegree_mul hb3' (inDegree_gen (R:=R) 1) using 1 <;> omega))
      (by convert inDegree_mul hb2' (inDegree_gen (R:=R) 0) using 1 <;> omega))
      (by convert inDegree_mul hb1' (inDegree_gen (R:=R) 2) using 1 <;> omega)
  have hy0d : d2 R y0= -(t • (cycle2 R^(m+1)*gen R 2)) := by
    dsimp [y0]
    rw [map_add,map_add,map_add,d2_odd hb3',d2_odd hb2',d2_odd hb1',d2_gen1,d2_gen0,d2_gen2,
      mul_zero,sub_zero,hd0,← hform3,show d2 R b2=x 2+b3*gen R 2 from hform2.symm,hb1d]
    dsimp [y1]
    simp only [add_mul,sub_mul,mul_add,smul_mul_assoc,mul_assoc,neg_add_rev]; abel
  have ht : t=0 := right_odd_scalar_boundary2 (v:=-y0) (by rw [map_neg,hy0d,neg_neg])
  rw [ht,zero_smul,zero_add] at hform1
  have hv1 : x 1=d2 R b1-(b3*gen R 0+b2*gen R 2) :=
    eq_sub_iff_add_eq.mpr (by simpa [y1,add_assoc] using hform1)
  obtain ⟨q,b0,hb0,hform0⟩:=(normalize2_even_odd (R:=R) (m+1)).1 y0 hy0
    (by rw [hy0d,ht,zero_smul,neg_zero])
  have hb0' : InDegree (2*m+1) b0 := by convert hb0 using 1 <;> omega
  have hv0 : x 0=q • cycle2 R^(m+1)+d2 R b0-(b3*gen R 1+b2*gen R 0+b1*gen R 2) :=
    eq_sub_iff_add_eq.mpr (by simpa [y0,add_assoc] using hform0)
  refine ⟨![b0,b1,b2,b3]-q • kill2 R m,?_,?_⟩
  · intro i
    apply inDegree_sub
    · fin_cases i <;> assumption
    · exact inDegree_smul q (kill2_degree m i)
  · rw [map_sub,map_smul,df_kill2]
    funext i
    fin_cases i <;> simp [df2,sign_odd hb0',sign_odd hb1',sign_odd hb2',sign_odd hb3',
      ← hform3,hv2,hv1,hv0,neg_mul] <;> abel

theorem resolution2_odd (m : ℕ) (x : F R 4) (hx : VectorDegree (2*m+1) x) (hd : df2 R x=0) :
    ∃ v : F R 4, VectorDegree (2*m) v ∧ df2 R v=x := by
  have h3 : d2 R (x 3)=0 := congrFun hd 3
  have h2 : d2 R (x 2)-x 3*gen R 2=0 := by
    simpa [df2,sign_odd (hx 3),neg_mul,sub_eq_add_neg] using congrFun hd 2
  have h1 : d2 R (x 1)-x 2*gen R 2-x 3*gen R 0=0 := by
    simpa [df2,sign_odd (hx 2),sign_odd (hx 3),neg_mul,sub_eq_add_neg] using congrFun hd 1
  have h0 : d2 R (x 0)-x 1*gen R 2-x 2*gen R 0-x 3*gen R 1=0 := by
    simpa [df2,sign_odd (hx 1),sign_odd (hx 2),sign_odd (hx 3),neg_mul,sub_eq_add_neg] using congrFun hd 0
  have hd2 : d2 R (x 2)=x 3*gen R 2 := sub_eq_zero.mp h2
  have hd1 : d2 R (x 1)=x 2*gen R 2+x 3*gen R 0 := by
    apply sub_eq_zero.mp; simpa only [sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm] using h1
  have hd0 : d2 R (x 0)=x 1*gen R 2+x 2*gen R 0+x 3*gen R 1 := by
    apply sub_eq_zero.mp; simpa only [sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm] using h0
  obtain ⟨r,b3,hb3,hform3⟩:=normalize2_odd_right m (x 3) (hx 3) h3
  let y2 := x 2-r • (cycle2 R^m*gen R 0)-b3*gen R 2
  have hy2 : InDegree (2*m+1) y2 :=
    inDegree_sub (inDegree_sub (hx 2) (inDegree_smul r (cp2_gen_degree m 0))) (inDegree_mul hb3 (inDegree_gen 2))
  have hy2d : d2 R y2=0 := by
    dsimp [y2]
    rw [map_sub,map_sub,map_smul,d2_even (cycle2_pow_degree m),d2_even hb3,
      cycle2_pow_closed,d2_gen0,d2_gen2,zero_mul,zero_add,mul_zero,add_zero,hd2,hform3]
    simp only [add_mul,smul_mul_assoc,mul_assoc]; abel
  obtain ⟨s,b2,hb2,hform2⟩:=normalize2_odd_right m y2 hy2 hy2d
  have hb2d : d2 R b2=y2-s • (cycle2 R^m*gen R 2) := by rw [hform2]; abel
  let y1 := x 1-r • (cycle2 R^m*gen R 1)-s • (cycle2 R^m*gen R 0)-b3*gen R 0-b2*gen R 2
  have hy1 : InDegree (2*m+1) y1 :=
    inDegree_sub (inDegree_sub (inDegree_sub (inDegree_sub (hx 1)
      (inDegree_smul r (cp2_gen_degree m 1))) (inDegree_smul s (cp2_gen_degree m 0)))
      (inDegree_mul hb3 (inDegree_gen 0))) (inDegree_mul hb2 (inDegree_gen 2))
  have hy1d : d2 R y1=0 := by
    dsimp [y1]
    rw [map_sub,map_sub,map_sub,map_sub,map_smul,map_smul,d2_even (cycle2_pow_degree m),
      d2_even (cycle2_pow_degree m),d2_even hb3,d2_even hb2,cycle2_pow_closed,
      d2_gen1,d2_gen0,d2_gen2,zero_mul,zero_add,zero_mul,zero_add,mul_zero,add_zero,hd1,hform3,hb2d]
    dsimp [y2]
    simp only [add_mul,sub_mul,mul_add,smul_mul_assoc,smul_add,mul_assoc]; abel
  obtain ⟨t,b1,hb1,hform1⟩:=normalize2_odd_right m y1 hy1 hy1d
  have hb1d : d2 R b1=y1-t • (cycle2 R^m*gen R 2) := by rw [hform1]; abel
  let y0 := x 0-s • (cycle2 R^m*gen R 1)-t • (cycle2 R^m*gen R 0)-b3*gen R 1-b2*gen R 0-b1*gen R 2
  have hy0 : InDegree (2*m+1) y0 :=
    inDegree_sub (inDegree_sub (inDegree_sub (inDegree_sub (inDegree_sub (hx 0)
      (inDegree_smul s (cp2_gen_degree m 1))) (inDegree_smul t (cp2_gen_degree m 0)))
      (inDegree_mul hb3 (inDegree_gen 1))) (inDegree_mul hb2 (inDegree_gen 0)))
      (inDegree_mul hb1 (inDegree_gen 2))
  have hy0d : d2 R y0=r • cycle2 R^(m+1) := by
    dsimp [y0]
    rw [map_sub,map_sub,map_sub,map_sub,map_sub,map_smul,map_smul,d2_even (cycle2_pow_degree m),
      d2_even (cycle2_pow_degree m),d2_even hb3,d2_even hb2,d2_even hb1,cycle2_pow_closed,
      d2_gen1,d2_gen0,d2_gen2,zero_mul,zero_add,zero_mul,zero_add,mul_zero,add_zero,hd0,hform3,hb2d,hb1d]
    dsimp [y2,y1]
    simp only [cycle2,pow_succ,add_mul,sub_mul,mul_add,smul_mul_assoc,smul_add,mul_assoc]; abel
  have hr : r=0 := even_scalar_boundary2 hy0d
  rw [hr,zero_smul,zero_add] at hform3
  have hv2 : x 2=s • (cycle2 R^m*gen R 2)+d2 R b2+b3*gen R 2 := by
    have h : x 2-b3*gen R 2=s • (cycle2 R^m*gen R 2)+d2 R b2 := by simpa [y2,hr] using hform2
    exact sub_eq_iff_eq_add.mp h
  have hv1 : x 1=t • (cycle2 R^m*gen R 2)+d2 R b1+s • (cycle2 R^m*gen R 0)+b3*gen R 0+b2*gen R 2 := by
    have h : x 1-s • (cycle2 R^m*gen R 0)-b3*gen R 0-b2*gen R 2=
        t • (cycle2 R^m*gen R 2)+d2 R b1 := by simpa [y1,hr] using hform1
    have h':=sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h))
    convert h' using 1 <;> abel
  obtain ⟨q,b0,hb0,hform0⟩:=normalize2_odd_right m y0 hy0 (by rw [hy0d,hr,zero_smul])
  have hv0 : x 0=q • (cycle2 R^m*gen R 2)+d2 R b0+s • (cycle2 R^m*gen R 1)+
      t • (cycle2 R^m*gen R 0)+b3*gen R 1+b2*gen R 0+b1*gen R 2 := by
    have h:=hform0
    dsimp [y0] at h
    have h':=sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h))))
    convert h' using 1 <;> abel
  refine ⟨![b0,b1+q • cycle2 R^m,b2+t • cycle2 R^m,b3+s • cycle2 R^m],?_,?_⟩
  · intro i; fin_cases i
    · exact hb0
    · exact inDegree_add hb1 (inDegree_smul q (cycle2_pow_degree m))
    · exact inDegree_add hb2 (inDegree_smul t (cycle2_pow_degree m))
    · exact inDegree_add hb3 (inDegree_smul s (cycle2_pow_degree m))
  · have he1:=inDegree_add hb1 (inDegree_smul q (cycle2_pow_degree m))
    have he2:=inDegree_add hb2 (inDegree_smul t (cycle2_pow_degree m))
    have he3:=inDegree_add hb3 (inDegree_smul s (cycle2_pow_degree m))
    funext i; fin_cases i <;>
      simp [df2,sign_even he1,sign_even he2,sign_even he3,map_add,map_smul,cycle2_pow_closed,
        hform3,hv2,hv1,hv0,add_mul,smul_mul_assoc] <;> abel

end
end MaoLuResolution
