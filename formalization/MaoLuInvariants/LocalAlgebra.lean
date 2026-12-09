import MaoLuInvariants.Coordinates
import Mathlib.RingTheory.Nilpotent.Basic

namespace MaoLuInvariants
open MaoLuExt Polynomial
noncomputable section
variable {k : Type} [Field k]

def constant3 : Truncated k 3 →ₐ[k] k where
  toFun := coord 0
  map_one' := by simp [coord_one]
  map_mul' x y := (coords_mul3 x y).1
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    change coord 0 (algebraMap k (Truncated k 3) r)=r
    rw [coord_scalar]
    simp

def constant4 : Truncated k 4 →ₐ[k] k where
  toFun := coord 0
  map_one' := by simp [coord_one]
  map_mul' x y := (coords_mul4 x y).1
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    change coord 0 (algebraMap k (Truncated k 4) r)=r
    rw [coord_scalar]
    simp

theorem nilpotent_constant3 (x : Truncated k 3) (h : IsNilpotent x) : coord 0 x=0 := by
  obtain ⟨n,hn⟩ := h
  have he := congrArg (constant3 (k:=k)) hn
  rw [map_pow,map_zero] at he
  exact pow_eq_zero he

theorem nilpotent_constant4 (x : Truncated k 4) (h : IsNilpotent x) : coord 0 x=0 := by
  obtain ⟨n,hn⟩ := h
  have he := congrArg (constant4 (k:=k)) hn
  rw [map_pow,map_zero] at he
  exact pow_eq_zero he

theorem zero_constant3 (x : Truncated k 3) (h : coord 0 x=0) :
    x=parameter3 (coord 1 x) (coord 2 x) := by
  have he := expand3 x
  simpa only [h,map_zero,zero_add,parameter3] using he

theorem zero_constant4 (x : Truncated k 4) (h : coord 0 x=0) :
    x=parameter4 (coord 1 x) (coord 2 x) (coord 3 x) := by
  have he := expand4 x
  simpa only [h,map_zero,zero_add,parameter4] using he

theorem nilpotent_iff_constant3 (x : Truncated k 3) : IsNilpotent x ↔ coord 0 x=0 := by
  refine ⟨nilpotent_constant3 x,fun h => ?_⟩
  rw [zero_constant3 x h]
  exact ⟨3,parameter3_cube _ _⟩

theorem nilpotent_iff_constant4 (x : Truncated k 4) : IsNilpotent x ↔ coord 0 x=0 := by
  refine ⟨nilpotent_constant4 x,fun h => ?_⟩
  rw [zero_constant4 x h]
  exact ⟨4,parameter4_fourth _ _ _⟩

theorem hom_root_constant3 (f : Truncated k 3 →ₐ[k] Truncated k 3) :
    coord 0 (f (root k 3))=0 :=
  nilpotent_constant3 _ ⟨3,by rw [← map_pow,root_nilpotent,map_zero]⟩

theorem hom_root_constant4 (f : Truncated k 4 →ₐ[k] Truncated k 4) :
    coord 0 (f (root k 4))=0 :=
  nilpotent_constant4 _ ⟨4,by rw [← map_pow,root_nilpotent,map_zero]⟩

end
end MaoLuInvariants
