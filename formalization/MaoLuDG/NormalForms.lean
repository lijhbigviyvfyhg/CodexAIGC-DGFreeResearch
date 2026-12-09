import MaoLuDG.Detectors
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

namespace MaoLuDG
noncomputable section
variable {R : Type} [CommRing R]

def NormalizeEven (D : PaperAlgebra R →ₗ[R] PaperAlgebra R) (c : PaperAlgebra R) (m : ℕ) : Prop :=
  ∀ x, InDegree (2*m) x → D x=0 → ∃ r : R, ∃ v : PaperAlgebra R,
    InDegree (2*m-1) v ∧ x=r • c^m+D v

def NormalizeOdd (D : PaperAlgebra R →ₗ[R] PaperAlgebra R) (c : PaperAlgebra R) (m : ℕ) : Prop :=
  ∀ x, InDegree (2*m+1) x → D x=0 → ∃ r : R, ∃ v : PaperAlgebra R,
    InDegree (2*m) v ∧ x=r • (gen R 2*c^m)+D v

theorem head_degree_pred {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) (hn : 1≤n) (i : Fin 3) :
    InDegree (n-1) (head i x) := by
  apply head_degree (n:=n-1)
  simpa only [Nat.sub_add_cancel hn] using hx

theorem gen_mul_degree (i : Fin 3) {n : ℕ} {x : PaperAlgebra R} (hx : InDegree n x) :
    InDegree (n+1) (gen R i*x) := by
  simpa only [Nat.add_comm 1 n] using inDegree_mul (inDegree_gen (R:=R) i) hx

theorem normalize_even_zero (D : PaperAlgebra R →ₗ[R] PaperAlgebra R) (c : PaperAlgebra R) :
    NormalizeEven D c 0 := by
  intro x hx _
  refine ⟨wordCoeff [] x,0,inDegree_zero _,?_⟩
  simpa [Algebra.smul_def] using degree_zero_scalar hx

theorem normalize1_odd_zero : NormalizeOdd (d1 R) (cycle1 R) 0 := by
  intro x hx hdx
  obtain ⟨h0,h1,h2⟩:=d1_cycle_components hdx
  have hd (i : Fin 3) : d1 R (head i x)=0 := by
    rw [degree_zero_scalar (head_degree hx i)];simp
  have hz0 : head 0 x=0 := by
    have h:=congrArg (head (R:=R) 2) ((hd 2).symm.trans h2)
    simpa using h.symm
  have hz1 : head 1 x=0 := by
    have h:=congrArg (head (R:=R) 1) ((hd 1).symm.trans h1)
    simpa using h.symm
  refine ⟨wordCoeff [] (head 2 x),0,inDegree_zero _,?_⟩
  calc
    x = gen R 2*head 2 x := by simpa [hz0,hz1] using front_decomposition_positive hx
    _ = gen R 2*algebraMap R (PaperAlgebra R) (wordCoeff [] (head 2 x)) :=
      congrArg (gen R 2*·) (degree_zero_scalar (head_degree hx 2))
    _ = _ := by
      simp only [pow_zero,mul_one,map_zero,add_zero,Algebra.smul_def]
      exact (Algebra.commutes' (R:=R) (A:=PaperAlgebra R) _ (gen R 2)).symm

theorem normalize2_odd_zero : NormalizeOdd (d2 R) (cycle2 R) 0 := by
  intro x hx hdx
  obtain ⟨h0,h1,h2⟩:=d2_cycle_components hdx
  have hd (i : Fin 3) : d2 R (head i x)=0 := by
    rw [degree_zero_scalar (head_degree hx i)];simp
  have hz1 : head 1 x=0 := by
    have h:=congrArg (head (R:=R) 2) ((hd 0).symm.trans h0)
    simpa using h.symm
  have hz0 : head 0 x=0 := by
    have h:=congrArg (head (R:=R) 2) ((hd 2).symm.trans h2)
    simpa [hz1] using h.symm
  refine ⟨wordCoeff [] (head 2 x),0,inDegree_zero _,?_⟩
  calc
    x = gen R 2*head 2 x := by simpa [hz0,hz1] using front_decomposition_positive hx
    _ = gen R 2*algebraMap R (PaperAlgebra R) (wordCoeff [] (head 2 x)) :=
      congrArg (gen R 2*·) (degree_zero_scalar (head_degree hx 2))
    _ = _ := by
      simp only [pow_zero,mul_one,map_zero,add_zero,Algebra.smul_def]
      exact (Algebra.commutes' (R:=R) (A:=PaperAlgebra R) _ (gen R 2)).symm

theorem d1_twisted_eliminate {v : PaperAlgebra R} (hv : d1 R v=gen R 1*v) :
    v=gen R 1*head 1 v-d1 R (head 1 v) := by
  have h:=d1_head1 v
  rw [hv,head_paper_gen_mul,if_pos rfl] at h
  exact h

theorem normalize1_even_step (m : ℕ) (ih : NormalizeOdd (d1 R) (cycle1 R) m) :
    NormalizeEven (d1 R) (cycle1 R) (m+1) := by
  intro x hx hdx
  have hx' : InDegree ((2*m+1)+1) x := by convert hx using 1 <;> omega
  have hdeg (i : Fin 3) : InDegree (2*m+1) (head i x) := head_degree hx' i
  obtain ⟨h0,h1,h2⟩:=d1_cycle_components hdx
  obtain ⟨r,ω,hω,hu⟩:=ih (head 0 x) (hdeg 0) h0
  have hb:=d1_twisted_eliminate h1
  let w' := head 2 x+gen R 2*ω-r • (gen R 0*cycle1 R^m)
  have hwdeg : InDegree (2*m+1) w' :=
    inDegree_sub (inDegree_add (hdeg 2) (gen_mul_degree 2 hω))
      (inDegree_smul r (gen_mul_degree 0 (cycle1_pow_degree m)))
  have hwclosed : d1 R w'=0 := by
    dsimp [w']
    rw [map_sub,map_add,map_smul,h2,d1_gen_mul,d1_gen_mul]
    simp only [d1_gen2,d1_gen0,cycle1_pow_closed,zero_mul,mul_zero,sub_zero,zero_sub]
    rw [hu]
    simp only [mul_add,mul_smul_comm,mul_assoc]
    abel
  obtain ⟨t,φ,hφ,hw⟩:=ih w' hwdeg hwclosed
  have hw' : head 2 x=(t • (gen R 2*cycle1 R^m)+d1 R φ+r • (gen R 0*cycle1 R^m))-gen R 2*ω := by
    have he : (head 2 x+gen R 2*ω)-r • (gen R 0*cycle1 R^m) = t • (gen R 2*cycle1 R^m)+d1 R φ := hw
    exact (eq_sub_iff_add_eq).mpr ((sub_eq_iff_eq_add).mp he)
  refine ⟨r,-gen R 0*ω+gen R 1*head 1 (head 1 x)+t • (gen R 0*cycle1 R^m)-gen R 2*φ,?_,?_⟩
  · have hg : InDegree (2*m+1)
        (-gen R 0*ω+gen R 1*head 1 (head 1 x)+t • (gen R 0*cycle1 R^m)-gen R 2*φ) :=
      inDegree_sub (inDegree_add (inDegree_add
        (by simpa only [neg_mul] using inDegree_neg (gen_mul_degree 0 hω))
        (gen_mul_degree 1 (head_degree (hdeg 1) 1)))
        (inDegree_smul t (gen_mul_degree 0 (cycle1_pow_degree m)))) (gen_mul_degree 2 hφ)
    convert hg using 1 <;> omega
  · calc
      x = gen R 0*(r • (gen R 2*cycle1 R^m)+d1 R ω) +
          gen R 1*(gen R 1*head 1 (head 1 x)-d1 R (head 1 (head 1 x))) +
          gen R 2*((t • (gen R 2*cycle1 R^m)+d1 R φ+r • (gen R 0*cycle1 R^m))-gen R 2*ω) :=
        (front_decomposition_positive hx').trans
          (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (gen R 0*·) hu)
            (congrArg (gen R 1*·) hb)) (congrArg (gen R 2*·) hw'))
      _ = _ := by
        simp only [map_sub,map_add,map_smul,neg_mul,map_neg,d1_gen_mul,d1_gen0,d1_gen1,d1_gen2,
          cycle1_pow_closed,zero_mul,mul_zero,sub_zero,zero_sub]
        simp only [pow_succ',cycle1,mul_add,add_mul,mul_sub,sub_mul,neg_mul,mul_neg,
          mul_smul_comm,smul_mul_assoc,smul_add,mul_assoc]
        abel

theorem normalize1_odd_step (m : ℕ) (hm : 0<m) (ih : NormalizeEven (d1 R) (cycle1 R) m) :
    NormalizeOdd (d1 R) (cycle1 R) m := by
  intro x hx hdx
  have hdeg (i : Fin 3) : InDegree (2*m) (head i x) := head_degree hx i
  obtain ⟨h0,h1,h2⟩:=d1_cycle_components hdx
  obtain ⟨r,ω,hω,hu⟩:=ih (head 0 x) (hdeg 0) h0
  have he : d1 R (head 2 x+gen R 2*ω)=r • (gen R 2*cycle1 R^m) := by
    rw [map_add,h2,d1_gen_mul,d1_gen2,hu]
    simp only [mul_add,mul_smul_comm,zero_mul,zero_sub]
    abel
  have hr : r=0 := cycle1_odd_scalar_boundary he
  have hu' : head 0 x=d1 R ω := by simpa [hr] using hu
  have hω' : InDegree (2*m) (gen R 2*ω) := by
    have hn : 2*m-1+1=2*m := by omega
    simpa only [hn] using gen_mul_degree 2 hω
  have he' : d1 R (head 2 x+gen R 2*ω)=0 := by simpa [hr] using he
  obtain ⟨t,η,hη,hw⟩:=ih (head 2 x+gen R 2*ω) (inDegree_add (hdeg 2) hω') he'
  have hw' : head 2 x=t • cycle1 R^m+d1 R η-gen R 2*ω :=
    (eq_sub_iff_add_eq).mpr hw
  have hb:=d1_twisted_eliminate h1
  refine ⟨t,-gen R 0*ω+gen R 1*head 1 (head 1 x)-gen R 2*η,?_,?_⟩
  · have hg : InDegree (2*m-1+1)
        (-gen R 0*ω+gen R 1*head 1 (head 1 x)-gen R 2*η) :=
      inDegree_sub (inDegree_add
        (by simpa only [neg_mul] using inDegree_neg (gen_mul_degree 0 hω))
        (gen_mul_degree 1 (head_degree_pred (hdeg 1) (by omega) 1))) (gen_mul_degree 2 hη)
    convert hg using 1 <;> omega
  · calc
      x = gen R 0*d1 R ω+gen R 1*(gen R 1*head 1 (head 1 x)-d1 R (head 1 (head 1 x)))+
          gen R 2*(t • cycle1 R^m+d1 R η-gen R 2*ω) :=
        (front_decomposition_positive hx).trans
          (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (gen R 0*·) hu')
            (congrArg (gen R 1*·) hb)) (congrArg (gen R 2*·) hw'))
      _ = _ := by
        simp only [map_sub,map_add,neg_mul,map_neg,d1_gen_mul,d1_gen0,d1_gen1,d1_gen2,zero_mul,zero_sub]
        simp only [mul_add,add_mul,mul_sub,sub_mul,neg_mul,mul_neg,mul_smul_comm,smul_mul_assoc,mul_assoc]
        abel

theorem normalize1_even_odd (m : ℕ) :
    NormalizeEven (d1 R) (cycle1 R) m ∧ NormalizeOdd (d1 R) (cycle1 R) m := by
  induction m with
  | zero => exact ⟨normalize_even_zero _ _,normalize1_odd_zero⟩
  | succ m ih =>
    have he:=normalize1_even_step m ih.2
    exact ⟨he,normalize1_odd_step (m+1) (by omega) he⟩

theorem normalize2_even_step (m : ℕ) (ih : NormalizeOdd (d2 R) (cycle2 R) m) :
    NormalizeEven (d2 R) (cycle2 R) (m+1) := by
  intro x hx hdx
  have hx' : InDegree ((2*m+1)+1) x := by convert hx using 1 <;> omega
  have hdeg (i : Fin 3) : InDegree (2*m+1) (head i x) := head_degree hx' i
  obtain ⟨h0,h1,h2⟩:=d2_cycle_components hdx
  obtain ⟨r,ω,hω,hv⟩:=ih (head 1 x) (hdeg 1) h1
  let u' := head 0 x+gen R 2*ω-r • (gen R 0*cycle2 R^m)
  have hudeg : InDegree (2*m+1) u' :=
    inDegree_sub (inDegree_add (hdeg 0) (gen_mul_degree 2 hω))
      (inDegree_smul r (gen_mul_degree 0 (cycle2_pow_degree m)))
  have huclosed : d2 R u'=0 := by
    dsimp [u']
    rw [map_sub,map_add,map_smul,h0,d2_gen_mul,d2_gen_mul]
    simp only [d2_gen2,d2_gen0,cycle2_pow_closed,zero_mul,mul_zero,sub_zero,zero_sub]
    rw [hv]
    simp only [mul_add,mul_smul_comm,mul_assoc]
    abel
  obtain ⟨s,φ,hφ,hu⟩:=ih u' hudeg huclosed
  have hu' : head 0 x=(s • (gen R 2*cycle2 R^m)+d2 R φ+r • (gen R 0*cycle2 R^m))-gen R 2*ω := by
    have he : (head 0 x+gen R 2*ω)-r • (gen R 0*cycle2 R^m) = s • (gen R 2*cycle2 R^m)+d2 R φ := hu
    exact (eq_sub_iff_add_eq).mpr ((sub_eq_iff_eq_add).mp he)
  let w' := head 2 x-(r • (gen R 1*cycle2 R^m)+s • (gen R 0*cycle2 R^m)-gen R 0*ω-gen R 2*φ)
  have hwdeg : InDegree (2*m+1) w' :=
    inDegree_sub (hdeg 2) (inDegree_sub (inDegree_sub (inDegree_add
      (inDegree_smul r (gen_mul_degree 1 (cycle2_pow_degree m)))
      (inDegree_smul s (gen_mul_degree 0 (cycle2_pow_degree m))))
      (gen_mul_degree 0 hω)) (gen_mul_degree 2 hφ))
  have hwclosed : d2 R w'=0 := by
    dsimp [w']
    rw [map_sub,map_sub,map_sub,map_add,map_smul,map_smul,h2]
    rw [hu',hv]
    simp only [d2_gen_mul,d2_gen0,d2_gen1,d2_gen2,cycle2_pow_closed,mul_zero,sub_zero,zero_mul,zero_sub]
    simp only [mul_add,add_mul,mul_sub,sub_mul,mul_smul_comm,smul_add,mul_assoc]
    abel
  obtain ⟨t,ξ,hξ,hw⟩:=ih w' hwdeg hwclosed
  have hw' : head 2 x=t • (gen R 2*cycle2 R^m)+d2 R ξ+
      (r • (gen R 1*cycle2 R^m)+s • (gen R 0*cycle2 R^m)-gen R 0*ω-gen R 2*φ) :=
    (sub_eq_iff_eq_add).mp hw
  refine ⟨r,s • (gen R 1*cycle2 R^m)+t • (gen R 0*cycle2 R^m)-gen R 1*ω-gen R 0*φ-gen R 2*ξ,?_,?_⟩
  · have hg : InDegree (2*m+1)
        (s • (gen R 1*cycle2 R^m)+t • (gen R 0*cycle2 R^m)-gen R 1*ω-gen R 0*φ-gen R 2*ξ) :=
      inDegree_sub (inDegree_sub (inDegree_sub (inDegree_add
        (inDegree_smul s (gen_mul_degree 1 (cycle2_pow_degree m)))
        (inDegree_smul t (gen_mul_degree 0 (cycle2_pow_degree m))))
        (gen_mul_degree 1 hω)) (gen_mul_degree 0 hφ)) (gen_mul_degree 2 hξ)
    convert hg using 1 <;> omega
  · calc
      x = gen R 0*((s • (gen R 2*cycle2 R^m)+d2 R φ+r • (gen R 0*cycle2 R^m))-gen R 2*ω)+
          gen R 1*(r • (gen R 2*cycle2 R^m)+d2 R ω)+
          gen R 2*(t • (gen R 2*cycle2 R^m)+d2 R ξ+
            (r • (gen R 1*cycle2 R^m)+s • (gen R 0*cycle2 R^m)-gen R 0*ω-gen R 2*φ)) :=
        (front_decomposition_positive hx').trans
          (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (gen R 0*·) hu')
            (congrArg (gen R 1*·) hv)) (congrArg (gen R 2*·) hw'))
      _ = _ := by
        simp only [map_sub,map_add,map_smul,d2_gen_mul,d2_gen0,d2_gen1,d2_gen2,
          cycle2_pow_closed,zero_mul,mul_zero,sub_zero,zero_sub]
        simp only [pow_succ',cycle2,mul_add,add_mul,mul_sub,sub_mul,neg_mul,mul_neg,
          mul_smul_comm,smul_mul_assoc,smul_add,mul_assoc]
        abel

theorem normalize2_odd_step (m : ℕ) (hm : 0<m) (ih : NormalizeEven (d2 R) (cycle2 R) m) :
    NormalizeOdd (d2 R) (cycle2 R) m := by
  intro x hx hdx
  have hdeg (i : Fin 3) : InDegree (2*m) (head i x) := head_degree hx i
  obtain ⟨h0,h1,h2⟩:=d2_cycle_components hdx
  obtain ⟨r,χ,hχ,hv⟩:=ih (head 1 x) (hdeg 1) h1
  have he : d2 R (head 0 x+gen R 2*χ)=r • (gen R 2*cycle2 R^m) := by
    rw [map_add,h0,d2_gen_mul,d2_gen2,hv]
    simp only [mul_add,mul_smul_comm,zero_mul,zero_sub]
    abel
  have hr : r=0 := cycle2_odd_scalar_boundary he
  have hv' : head 1 x=d2 R χ := by simpa [hr] using hv
  have hχ' (i : Fin 3) : InDegree (2*m) (gen R i*χ) := by
    have hn : 2*m-1+1=2*m := by omega
    simpa only [hn] using gen_mul_degree i hχ
  have he' : d2 R (head 0 x+gen R 2*χ)=0 := by simpa [hr] using he
  obtain ⟨s,ω,hω,hu⟩:=ih (head 0 x+gen R 2*χ) (inDegree_add (hdeg 0) (hχ' 2)) he'
  have hu' : head 0 x=s • cycle2 R^m+d2 R ω-gen R 2*χ := (eq_sub_iff_add_eq).mpr hu
  have he2 : d2 R (head 2 x+gen R 0*χ+gen R 2*ω)=s • (gen R 2*cycle2 R^m) := by
    rw [map_add,map_add,h2,hu',hv']
    simp only [d2_gen_mul,d2_gen0,d2_gen2,zero_mul,zero_sub,mul_add,mul_sub,mul_smul_comm,mul_assoc]
    abel
  have hs : s=0 := cycle2_odd_scalar_boundary he2
  have hu'' : head 0 x=d2 R ω-gen R 2*χ := by simpa [hs] using hu'
  have hω' : InDegree (2*m) (gen R 2*ω) := by
    have hn : 2*m-1+1=2*m := by omega
    simpa only [hn] using gen_mul_degree 2 hω
  have he2' : d2 R (head 2 x+gen R 0*χ+gen R 2*ω)=0 := by simpa [hs] using he2
  obtain ⟨t,η,hη,hw⟩:=ih (head 2 x+gen R 0*χ+gen R 2*ω)
    (inDegree_add (inDegree_add (hdeg 2) (hχ' 0)) hω') he2'
  have hw' : head 2 x=(t • cycle2 R^m+d2 R η-gen R 2*ω)-gen R 0*χ :=
    (eq_sub_iff_add_eq).mpr ((eq_sub_iff_add_eq).mpr hw)
  refine ⟨t,-gen R 1*χ-gen R 0*ω-gen R 2*η,?_,?_⟩
  · have hg : InDegree (2*m-1+1) (-gen R 1*χ-gen R 0*ω-gen R 2*η) :=
      inDegree_sub (inDegree_sub
        (by simpa only [neg_mul] using inDegree_neg (gen_mul_degree 1 hχ))
        (gen_mul_degree 0 hω)) (gen_mul_degree 2 hη)
    convert hg using 1 <;> omega
  · calc
      x = gen R 0*(d2 R ω-gen R 2*χ)+gen R 1*d2 R χ+
          gen R 2*((t • cycle2 R^m+d2 R η-gen R 2*ω)-gen R 0*χ) :=
        (front_decomposition_positive hx).trans
          (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg (gen R 0*·) hu'')
            (congrArg (gen R 1*·) hv')) (congrArg (gen R 2*·) hw'))
      _ = _ := by
        simp only [map_sub,neg_mul,map_neg,d2_gen_mul,d2_gen0,d2_gen1,d2_gen2,zero_mul,zero_sub]
        simp only [mul_add,add_mul,mul_sub,sub_mul,neg_mul,mul_neg,mul_smul_comm,mul_assoc]
        abel

theorem normalize2_even_odd (m : ℕ) :
    NormalizeEven (d2 R) (cycle2 R) m ∧ NormalizeOdd (d2 R) (cycle2 R) m := by
  induction m with
  | zero => exact ⟨normalize_even_zero _ _,normalize2_odd_zero⟩
  | succ m ih =>
    have he:=normalize2_even_step m ih.2
    exact ⟨he,normalize2_odd_step (m+1) (by omega) he⟩

end
end MaoLuDG
