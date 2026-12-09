import MaoLuFiniteHom

namespace MaoLuDerivedObstruction
open MaoLuExt MaoLuInvariants MaoLuRetracts
noncomputable section
variable (k : Type) [Field k]

theorem truncated3_nilpotent_cube_zero (x : Truncated k 3) (hx : IsNilpotent x) : x ^ 3 = 0 := by
  have hc : constant3 x = 0 := (hx.map (constant3 (k := k)).toRingHom).eq_zero
  have hm : x ∈ RingHom.ker (constant3 (k := k)).toRingHom := hc
  have hp := Ideal.pow_mem_pow hm 3
  rw [constant3_kernel_cube k] at hp
  exact hp

theorem truncated4_root_cube_ne_zero : (root k 4) ^ 3 ≠ 0 := by
  intro h
  have hc := congrArg (coord (R := k) (n := 4) (3 : Fin 4)) h
  have hh : coord (3 : Fin 4) ((root k 4)^3) = 1 := by
    rw [coord_pow]
    rfl
  rw [hh, map_zero] at hc
  exact one_ne_zero hc

/-- The obstruction is an invariant of the abstract rings, without requiring
an isomorphism to respect the base field. -/
theorem truncated3_not_ringEquiv_truncated4 : ¬ Nonempty (Truncated k 3 ≃+* Truncated k 4) := by
  rintro ⟨e⟩
  let x := e.symm (root k 4)
  have hx : IsNilpotent x := ⟨4, by
    dsimp [x]
    rw [← map_pow, root_nilpotent, map_zero]⟩
  have hcube := congrArg e (truncated3_nilpotent_cube_zero k x hx)
  have he : e x = root k 4 := e.apply_symm_apply _
  rw [map_pow, map_zero, he] at hcube
  exact truncated4_root_cube_ne_zero k hcube

end
end MaoLuDerivedObstruction
