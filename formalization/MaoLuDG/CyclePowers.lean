import MaoLuDG.Components

namespace MaoLuDG
noncomputable section
variable {R : Type} [CommRing R]

theorem inDegree_pow {L : Type} [DecidableEq L] {n : ℕ} {x : FreeAlgebra R L}
    (hx : InDegree n x) (m : ℕ) : InDegree (n*m) (x^m) := by
  induction m with
  | zero => simpa using inDegree_scalar (R:=R) (L:=L) 1
  | succ m ih => simpa [pow_succ,Nat.mul_succ] using inDegree_mul ih hx

theorem cycle1_pow_closed (m : ℕ) : d1 R (cycle1 R^m)=0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ,d1_mul,ih,cycle1_closed]

theorem cycle2_pow_closed (m : ℕ) : d2 R (cycle2 R^m)=0 := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ,d2_mul,ih,cycle2_closed]

theorem cycle1_odd_closed (m : ℕ) : d1 R (gen R 2*cycle1 R^m)=0 := by
  simp [d1_mul,cycle1_pow_closed]

theorem cycle2_odd_closed (m : ℕ) : d2 R (gen R 2*cycle2 R^m)=0 := by
  simp [d2_mul,cycle2_pow_closed]

theorem cycle1_pow_degree (m : ℕ) : InDegree (2*m) (cycle1 R^m) := inDegree_pow cycle1_degree m
theorem cycle2_pow_degree (m : ℕ) : InDegree (2*m) (cycle2 R^m) := inDegree_pow cycle2_degree m
theorem cycle1_odd_degree (m : ℕ) : InDegree (2*m+1) (gen R 2*cycle1 R^m) := by
  simpa [Nat.add_comm] using inDegree_mul (inDegree_gen (R:=R) 2) (cycle1_pow_degree m)
theorem cycle2_odd_degree (m : ℕ) : InDegree (2*m+1) (gen R 2*cycle2 R^m) := by
  simpa [Nat.add_comm] using inDegree_mul (inDegree_gen (R:=R) 2) (cycle2_pow_degree m)

theorem d1_gen_mul (i : Fin 3) (x : PaperAlgebra R) :
    d1 R (gen R i*x)=d1 R (gen R i)*x-gen R i*d1 R x := by
  simp [d1_mul,neg_mul,sub_eq_add_neg]

theorem d2_gen_mul (i : Fin 3) (x : PaperAlgebra R) :
    d2 R (gen R i*x)=d2 R (gen R i)*x-gen R i*d2 R x := by
  simp [d2_mul,neg_mul,sub_eq_add_neg]

end
end MaoLuDG
