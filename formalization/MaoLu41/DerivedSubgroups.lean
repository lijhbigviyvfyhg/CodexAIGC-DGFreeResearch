import MaoLu41.Coordinates

namespace MaoLu41
variable {k : Type*} [Field k] [CharZero k]

def half : kˣ := (Units.mk0 (2:k) (by norm_num))⁻¹

theorem commutator1_witness (b : k) :
    ⁅(Weighted.diag half : G1 k), u1 b⁆ = u1 b := by
  rw [u1,Weighted.commutator_diag_u]
  apply Weighted.ext
  · rfl
  · funext i; norm_num [half]

theorem commutator2_witness (b c : k) :
    ⁅(Weighted.diag half : G2 k), u2 b ((c+2*b^2)/3)⁆ = u2 b c := by
  rw [u2,Weighted.commutator_diag_u]
  apply Weighted.ext
  · rfl
  · funext i; fin_cases i <;> norm_num [half,weight2,u2] <;> field_simp <;> ring

theorem g1_commutator_eq_kernel : commutator (G1 k) = K1 := by
  apply le_antisymm Weighted.commutator_le_kernel
  intro g hg
  rw [kernel1_param hg, ← commutator1_witness]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem g2_commutator_eq_kernel : commutator (G2 k) = K2 := by
  apply le_antisymm Weighted.commutator_le_kernel
  intro g hg
  rw [kernel2_param hg, ← commutator2_witness]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

omit [CharZero k] in
theorem K1_abelian (g h : K1 (k:=k)) : g*h = h*g := Weighted.kernel_commute g h
omit [CharZero k] in
theorem K2_abelian (g h : K2 (k:=k)) : g*h = h*g := Weighted.kernel_commute g h

end MaoLu41
