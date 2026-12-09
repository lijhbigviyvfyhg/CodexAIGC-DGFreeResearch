import MaoLuInvariants.LocalAlgebra
import Mathlib.RingTheory.LocalRing.Basic

namespace MaoLuInvariants
open MaoLuExt
noncomputable section
variable {k : Type} [Field k]

theorem isUnit_iff_constant3 (x : Truncated k 3) : IsUnit x ↔ coord 0 x≠0 := by
  constructor
  · intro hx
    exact isUnit_iff_ne_zero.mp (hx.map (constant3 (k:=k)))
  · intro hx
    let c := algebraMap k (Truncated k 3) (coord 0 x)
    have hc : coord 0 c=coord 0 x := by rw [coord_scalar]; simp
    have hn : IsNilpotent (x-c) := (nilpotent_iff_constant3 _).mpr (by simp only [map_sub,hc,sub_self])
    have hu : IsUnit c := (isUnit_iff_ne_zero.mpr hx).map (algebraMap k (Truncated k 3))
    simpa only [sub_add_cancel] using hn.isUnit_add_right_of_commute hu (Commute.all _ _)

theorem isUnit_iff_constant4 (x : Truncated k 4) : IsUnit x ↔ coord 0 x≠0 := by
  constructor
  · intro hx
    exact isUnit_iff_ne_zero.mp (hx.map (constant4 (k:=k)))
  · intro hx
    let c := algebraMap k (Truncated k 4) (coord 0 x)
    have hc : coord 0 c=coord 0 x := by rw [coord_scalar]; simp
    have hn : IsNilpotent (x-c) := (nilpotent_iff_constant4 _).mpr (by simp only [map_sub,hc,sub_self])
    have hu : IsUnit c := (isUnit_iff_ne_zero.mpr hx).map (algebraMap k (Truncated k 4))
    simpa only [sub_add_cancel] using hn.isUnit_add_right_of_commute hu (Commute.all _ _)

theorem truncated3_nontrivial : Nontrivial (Truncated k 3) := by
  apply nontrivial_of_ne (1 : Truncated k 3) 0
  intro h
  have hh := congrArg (coord (0 : Fin 3)) h
  simpa [coord_one] using hh

theorem truncated4_nontrivial : Nontrivial (Truncated k 4) := by
  apply nontrivial_of_ne (1 : Truncated k 4) 0
  intro h
  have hh := congrArg (coord (0 : Fin 4)) h
  simpa [coord_one] using hh

theorem truncated3_local : IsLocalRing (Truncated k 3) := by
  letI := truncated3_nontrivial (k:=k)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases h : coord 0 x=0
  · right
    apply (isUnit_iff_constant3 _).mpr
    simp only [map_sub,coord_one,h,Fin.val_zero,ite_true,sub_zero,ne_eq,one_ne_zero,not_false_eq_true]
  · exact Or.inl ((isUnit_iff_constant3 _).mpr h)

theorem truncated4_local : IsLocalRing (Truncated k 4) := by
  letI := truncated4_nontrivial (k:=k)
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro x
  by_cases h : coord 0 x=0
  · right
    apply (isUnit_iff_constant4 _).mpr
    simp only [map_sub,coord_one,h,Fin.val_zero,ite_true,sub_zero,ne_eq,one_ne_zero,not_false_eq_true]
  · exact Or.inl ((isUnit_iff_constant4 _).mpr h)

end
end MaoLuInvariants
