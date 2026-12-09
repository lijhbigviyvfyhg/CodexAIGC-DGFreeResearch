import MaoLuShiftTwists

namespace MaoLuLocalTilting
open MaoLuExt MaoLuInvariants
noncomputable section
variable (R : Type) [CommRing R] [Nontrivial R]

def truncatedSocle (n : ℕ) : Truncated R n := (root R n)^(n-1)

theorem truncatedSocle_ne_zero (n : ℕ) (hn : 0<n) : truncatedSocle R n ≠ 0 := by
  intro h
  have he := congrArg (coord (⟨n-1,by omega⟩ : Fin n)) h
  change coord (⟨n-1,by omega⟩ : Fin n) ((root R n)^(n-1)) = coord (⟨n-1,by omega⟩ : Fin n) 0 at he
  rw [coord_pow,map_zero,if_pos rfl] at he
  exact one_ne_zero he

theorem truncatedSocle_mul (n : ℕ) (hn : 0<n) (x : Truncated R n) :
    truncatedSocle R n * x = coord (⟨0,hn⟩ : Fin n) x • truncatedSocle R n := by
  classical
  change (root R n)^(n-1) * x = _
  conv_lhs => rw [expand x]
  simp only [Finset.mul_sum,mul_smul_comm,←pow_add]
  have hp (j : Fin n) : (root R n)^(n-1+j.val) =
      if j=(⟨0,hn⟩ : Fin n) then (root R n)^(n-1) else 0 := by
    by_cases hj : j=(⟨0,hn⟩ : Fin n)
    · simp [hj]
    · rw [if_neg hj]
      have hv : 0<j.val := by
        by_contra h0
        apply hj
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      exact root_pow_zero (by omega)
  simp only [hp,smul_ite,smul_zero]
  simp [truncatedSocle]

theorem truncatedSocle_ann_constant (n : ℕ) (hn : 0<n) (x : Truncated R n)
    (hx : coord (⟨0,hn⟩ : Fin n) x = 0) : truncatedSocle R n*x = 0 := by
  rw [truncatedSocle_mul R n hn x,hx,zero_smul]

theorem truncatedRoot_ne_zero (n : ℕ) (hn : 1<n) : root R n≠0 := by
  intro hz
  have hc : coord (⟨1,hn⟩ : Fin n) (root R n)=1 := by
    simpa using coord_pow (⟨1,hn⟩ : Fin n) 1
  have he := congrArg (coord (⟨1,hn⟩ : Fin n)) hz
  exact one_ne_zero (hc.symm.trans (he.trans (map_zero _)))

theorem truncatedSocle_ann_rootIdeal (n : ℕ) (hn : 0<n) (x : Truncated R n)
    (hx : x∈Ideal.span ({root R n} : Set (Truncated R n))) : truncatedSocle R n*x=0 := by
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hx
  have hp : (root R n)^(n-1)*root R n=0 := by
    rw [←pow_succ,Nat.sub_add_cancel hn,root_nilpotent]
  rw [ha,truncatedSocle,←mul_assoc,hp,zero_mul]

variable (k : Type) [Field k]

theorem truncatedSocle3_ann (x : Truncated k 3)
    (hx : x ∈ RingHom.ker (constant3 (k := k)).toRingHom) : truncatedSocle k 3*x=0 :=
  truncatedSocle_ann_constant k 3 (by decide) x hx

theorem truncatedSocle4_ann (x : Truncated k 4)
    (hx : x ∈ RingHom.ker (constant4 (k := k)).toRingHom) : truncatedSocle k 4*x=0 :=
  truncatedSocle_ann_constant k 4 (by decide) x hx

end
end MaoLuLocalTilting
