import MaoLuResolution.RightNormal

namespace MaoLuResolution
open MaoLuDG
noncomputable section
variable {R : Type} [CommRing R]

theorem cp1_gen_degree (m : ℕ) (i : Fin 3) : InDegree (2*m+1) (cycle1 R^m*gen R i) :=
  inDegree_mul (cycle1_pow_degree m) (inDegree_gen i)

def kill1 (R : Type) [CommRing R] (m : ℕ) : F R 3 :=
  ![0,cycle1 R^m*gen R 0,cycle1 R^m*gen R 2]

theorem kill1_degree (m : ℕ) : VectorDegree (2*m+1) (kill1 R m) := by
  intro i; fin_cases i
  · exact inDegree_zero _
  · exact cp1_gen_degree m 0
  · exact cp1_gen_degree m 2

theorem df_kill1 (m : ℕ) : df1 R (kill1 R m)=![-cycle1 R^(m+1),0,0] := by
  have ha : d1 R (cycle1 R^m*gen R 0)=cycle1 R^m*(gen R 2*gen R 2) := by
    rw [d1_even (cycle1_pow_degree m),cycle1_pow_closed,d1_gen0,zero_mul,zero_add]
  have hz : d1 R (cycle1 R^m*gen R 2)=0 := by
    rw [d1_even (cycle1_pow_degree m),cycle1_pow_closed,d1_gen2,zero_mul,mul_zero,add_zero]
  funext i; fin_cases i <;>
    simp [df1,kill1,ha,hz,sign_odd (cp1_gen_degree (R:=R) m 0),
      sign_odd (cp1_gen_degree (R:=R) m 2),mul_assoc,neg_mul]
  all_goals simp [pow_succ,cycle1,mul_add,mul_assoc]; abel

theorem resolution1_even (m : ℕ) (x : F R 3) (hx : VectorDegree (2*(m+1)) x) (hd : df1 R x=0) :
    ∃ v : F R 3, VectorDegree (2*m+1) v ∧ df1 R v=x := by
  have h2 : d1 R (x 2)=0 := congrFun hd 2
  have h1 : d1 R (x 1)+x 2*gen R 2=0 := by
    simpa only [df1,LinearMap.coe_mk,AddHom.coe_mk,Matrix.cons_val_one,Matrix.cons_val_zero,
      Pi.zero_apply,sign_even (hx 2)] using congrFun hd 1
  have h0 : d1 R (x 0)+x 1*gen R 2+x 2*gen R 0=0 := by
    simpa only [df1,LinearMap.coe_mk,AddHom.coe_mk,Matrix.cons_val_zero,
      Pi.zero_apply,sign_even (hx 1),sign_even (hx 2)] using congrFun hd 0
  have hd1 : d1 R (x 1)= -(x 2*gen R 2) := eq_neg_iff_add_eq_zero.mpr h1
  have hd0 : d1 R (x 0)= -(x 1*gen R 2+x 2*gen R 0) :=
    eq_neg_iff_add_eq_zero.mpr (by simpa only [add_assoc] using h0)
  obtain ⟨r,b2,hb2,hform2⟩:=(normalize1_even_odd (R:=R) (m+1)).1 (x 2) (hx 2) h2
  have hb2' : InDegree (2*m+1) b2 := by convert hb2 using 1 <;> omega
  have hy1 : InDegree (2*(m+1)) (x 1+b2*gen R 2) :=
    inDegree_add (hx 1) (by convert inDegree_mul hb2' (inDegree_gen (R:=R) 2) using 1 <;> omega)
  have hy1d : d1 R (x 1+b2*gen R 2)= -(r • (cycle1 R^(m+1)*gen R 2)) := by
    rw [map_add,d1_odd hb2',d1_gen2,mul_zero,sub_zero,hd1,hform2]
    simp only [add_mul,smul_mul_assoc,neg_add_rev]
    abel
  have hr : r=0 := right_odd_scalar_boundary1 (v:=-(x 1+b2*gen R 2))
    (by rw [map_neg,hy1d,neg_neg])
  rw [hr,zero_smul,zero_add] at hform2
  obtain ⟨s,b1,hb1,hform1⟩:=(normalize1_even_odd (R:=R) (m+1)).1
    (x 1+b2*gen R 2) hy1 (by rw [hy1d,hr,zero_smul,neg_zero])
  have hb1' : InDegree (2*m+1) b1 := by convert hb1 using 1 <;> omega
  have hb1d : d1 R b1=x 1+b2*gen R 2-s • cycle1 R^(m+1) := by rw [hform1]; abel
  have hy0 : InDegree (2*(m+1)) (x 0+b2*gen R 0+b1*gen R 2) :=
    inDegree_add (inDegree_add (hx 0)
      (by convert inDegree_mul hb2' (inDegree_gen (R:=R) 0) using 1 <;> omega))
      (by convert inDegree_mul hb1' (inDegree_gen (R:=R) 2) using 1 <;> omega)
  have hy0d : d1 R (x 0+b2*gen R 0+b1*gen R 2)= -(s • (cycle1 R^(m+1)*gen R 2)) := by
    rw [map_add,map_add,d1_odd hb2',d1_odd hb1',d1_gen0,d1_gen2,mul_zero,sub_zero,hd0,← hform2,hb1d]
    simp only [add_mul,sub_mul,smul_mul_assoc,mul_assoc,neg_add_rev]
    abel
  have hs : s=0 := right_odd_scalar_boundary1 (v:=-(x 0+b2*gen R 0+b1*gen R 2))
    (by rw [map_neg,hy0d,neg_neg])
  rw [hs,zero_smul,zero_add] at hform1
  have hv1 : x 1=d1 R b1-b2*gen R 2 := eq_sub_iff_add_eq.mpr hform1
  obtain ⟨t,b0,hb0,hform0⟩:=(normalize1_even_odd (R:=R) (m+1)).1
    (x 0+b2*gen R 0+b1*gen R 2) hy0 (by rw [hy0d,hs,zero_smul,neg_zero])
  have hb0' : InDegree (2*m+1) b0 := by convert hb0 using 1 <;> omega
  have hv0 : x 0=t • cycle1 R^(m+1)+d1 R b0-(b2*gen R 0+b1*gen R 2) :=
    eq_sub_iff_add_eq.mpr (by simpa only [add_assoc] using hform0)
  refine ⟨![b0,b1,b2]-t • kill1 R m,?_,?_⟩
  · intro i
    apply inDegree_sub
    · fin_cases i <;> assumption
    · exact inDegree_smul t (kill1_degree m i)
  · rw [map_sub,map_smul,df_kill1]
    funext i
    fin_cases i <;> simp [df1,sign_odd hb0',sign_odd hb1',sign_odd hb2',← hform2,hv1,hv0,neg_mul] <;> abel

theorem resolution1_odd (m : ℕ) (x : F R 3) (hx : VectorDegree (2*m+1) x) (hd : df1 R x=0) :
    ∃ v : F R 3, VectorDegree (2*m) v ∧ df1 R v=x := by
  have h2 : d1 R (x 2)=0 := congrFun hd 2
  have h1 : d1 R (x 1)-x 2*gen R 2=0 := by
    simpa [df1,sign_odd (hx 2),neg_mul,sub_eq_add_neg] using congrFun hd 1
  have h0 : d1 R (x 0)-x 1*gen R 2-x 2*gen R 0=0 := by
    simpa [df1,sign_odd (hx 1),sign_odd (hx 2),neg_mul,sub_eq_add_neg] using congrFun hd 0
  have hd1 : d1 R (x 1)=x 2*gen R 2 := sub_eq_zero.mp h1
  have hd0 : d1 R (x 0)=x 1*gen R 2+x 2*gen R 0 := by
    apply sub_eq_zero.mp
    simpa only [sub_eq_add_neg,neg_add_rev,add_assoc,add_comm,add_left_comm] using h0
  obtain ⟨r,b2,hb2,hform2⟩:=normalize1_odd_right m (x 2) (hx 2) h2
  let y1 := x 1-r • (cycle1 R^m*gen R 0)-b2*gen R 2
  have hy1 : InDegree (2*m+1) y1 :=
    inDegree_sub (inDegree_sub (hx 1) (inDegree_smul r (cp1_gen_degree m 0)))
      (inDegree_mul hb2 (inDegree_gen 2))
  have hy1d : d1 R y1=0 := by
    dsimp [y1]
    rw [map_sub,map_sub,map_smul,d1_even (cycle1_pow_degree m),d1_even hb2,
      cycle1_pow_closed,d1_gen0,d1_gen2,zero_mul,zero_add,mul_zero,add_zero,hd1,hform2]
    simp only [add_mul,smul_mul_assoc,mul_assoc]
    abel
  obtain ⟨s,b1,hb1,hform1⟩:=normalize1_odd_right m y1 hy1 hy1d
  have hb1d : d1 R b1=y1-s • (cycle1 R^m*gen R 2) := by rw [hform1]; abel
  let y0 := x 0-b2*gen R 0-b1*gen R 2-s • (cycle1 R^m*gen R 0)
  have hy0 : InDegree (2*m+1) y0 :=
    inDegree_sub (inDegree_sub (inDegree_sub (hx 0) (inDegree_mul hb2 (inDegree_gen 0)))
      (inDegree_mul hb1 (inDegree_gen 2))) (inDegree_smul s (cp1_gen_degree m 0))
  have hy0d : d1 R y0=r • cycle1 R^(m+1) := by
    dsimp [y0]
    rw [map_sub,map_sub,map_sub,map_smul,d1_even hb2,d1_even hb1,d1_even (cycle1_pow_degree m),
      cycle1_pow_closed,d1_gen0,d1_gen2,zero_mul,zero_add,mul_zero,add_zero,hd0,hform2,hb1d]
    dsimp [y1]
    simp only [cycle1,pow_succ,add_mul,sub_mul,smul_mul_assoc,smul_add,mul_add,mul_assoc]
    abel
  have hr : r=0 := even_scalar_boundary1 hy0d
  rw [hr,zero_smul,zero_add] at hform2
  have hform1' : x 1-b2*gen R 2=s • (cycle1 R^m*gen R 2)+d1 R b1 := by
    simpa [y1,hr] using hform1
  obtain ⟨t,b0,hb0,hform0⟩:=normalize1_odd_right m y0 hy0 (by rw [hy0d,hr,zero_smul])
  have hv1 : x 1=s • (cycle1 R^m*gen R 2)+d1 R b1+b2*gen R 2 :=
    sub_eq_iff_eq_add.mp hform1'
  have hv0 : x 0=t • (cycle1 R^m*gen R 2)+d1 R b0+b2*gen R 0+b1*gen R 2+s • (cycle1 R^m*gen R 0) := by
    have h:=hform0
    dsimp [y0] at h
    have h':=sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h))
    convert h' using 1 <;> abel
  refine ⟨![b0,b1+t • cycle1 R^m,b2+s • cycle1 R^m],?_,?_⟩
  · intro i; fin_cases i
    · exact hb0
    · exact inDegree_add hb1 (inDegree_smul t (cycle1_pow_degree m))
    · exact inDegree_add hb2 (inDegree_smul s (cycle1_pow_degree m))
  · have he1 : InDegree (2*m) (b1+t • cycle1 R^m) := inDegree_add hb1 (inDegree_smul t (cycle1_pow_degree m))
    have he2 : InDegree (2*m) (b2+s • cycle1 R^m) := inDegree_add hb2 (inDegree_smul s (cycle1_pow_degree m))
    funext i; fin_cases i <;>
      simp [df1,sign_even he1,sign_even he2,map_add,map_smul,cycle1_pow_closed,
        hform2,hv1,hv0,add_mul,smul_mul_assoc] <;> abel

end
end MaoLuResolution
