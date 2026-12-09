import MaoLuRetracts.CoefficientIdeals

namespace MaoLuRetracts
open MaoLuInvariants MaoLuExt
noncomputable section
variable (k : Type) [Field k]

theorem constant3_kernel_eq_span : RingHom.ker (constant3 (k := k)).toRingHom=
    Ideal.span ({root k 3} : Set (Truncated k 3)) := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_span_singleton]
    refine ⟨algebraMap k _ (coord 1 x)+algebraMap k _ (coord 2 x)*root k 3,?_⟩
    have he := zero_constant3 x hx
    exact he.trans (by simp only [parameter3,Algebra.smul_def]; ring)
  · apply Ideal.span_le.mpr
    intro x hx
    have hx' : x=root k 3 := Set.mem_singleton_iff.mp hx
    subst x
    change coord 0 (root k 3)=0
    simp [coord_root]

theorem constant4_kernel_eq_span : RingHom.ker (constant4 (k := k)).toRingHom=
    Ideal.span ({root k 4} : Set (Truncated k 4)) := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_span_singleton]
    refine ⟨algebraMap k _ (coord 1 x)+algebraMap k _ (coord 2 x)*root k 4+
      algebraMap k _ (coord 3 x)*(root k 4)^2,?_⟩
    have he := zero_constant4 x hx
    exact he.trans (by simp only [parameter4,Algebra.smul_def]; ring)
  · apply Ideal.span_le.mpr
    intro x hx
    have hx' : x=root k 4 := Set.mem_singleton_iff.mp hx
    subst x
    change coord 0 (root k 4)=0
    simp [coord_root]

theorem constant3_kernel_cube : (RingHom.ker (constant3 (k := k)).toRingHom)^3=⊥ := by
  rw [constant3_kernel_eq_span,Ideal.span_singleton_pow,root_nilpotent,Ideal.span_singleton_eq_bot]

theorem constant4_kernel_fourth : (RingHom.ker (constant4 (k := k)).toRingHom)^4=⊥ := by
  rw [constant4_kernel_eq_span,Ideal.span_singleton_pow,root_nilpotent,Ideal.span_singleton_eq_bot]

end
end MaoLuRetracts
