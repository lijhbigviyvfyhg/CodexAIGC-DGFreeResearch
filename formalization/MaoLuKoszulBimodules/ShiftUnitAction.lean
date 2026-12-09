import MaoLuKoszulBimodules.ResolutionOrdinary
import MaoLuInvariants.Truncated

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt MaoLuInvariants
noncomputable section
variable {k : Type} [CommRing k] [Nontrivial k]
variable {D : DGData k} {n : ℕ}

theorem shift_pow_scalarVector_zero (hn : 0<n) (m : ℕ) (hm : m≠0) (r : k) :
    ((shift k n)^m) (scalarVector (⟨0,hn⟩ : Fin n) r)=0 := by
  funext l
  rw [shift_pow]
  split_ifs with hl
  · have h : (⟨0,hn⟩ : Fin n)≠⟨l.val+m,hl⟩ := by
      intro h
      have he := congrArg Fin.val h
      dsimp at he
      omega
    simp [scalarVector,cell,h]
  · rfl

def zeroEndApplyVector (S : FiniteSemiFree D n) (v : F k n) : zeroEnd S→ₗ[k]F k n where
  toFun f := f.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem polynomialEndMap_basis (S : FiniteSemiFree D n) (t : zeroEnd S) (ht : t^n=0)
    (j : Fin n) : polynomialEndMap S t ht (truncatedBasis k n j)=t^j.val := by
  rw [truncatedBasis_apply,map_pow,polynomialEndMap_root]

theorem polynomialEndMap_scalarVector (S : FiniteSemiFree D n)
    (t : zeroEnd S) (ht : t^n=0) (hs : t.val=shift k n) (hn : 0<n)
    (e : Truncated k n) (r : k) :
    (polynomialEndMap S t ht e).val (scalarVector (⟨0,hn⟩ : Fin n) r)=
      coord (⟨0,hn⟩ : Fin n) e • scalarVector (⟨0,hn⟩ : Fin n) r := by
  let L := (zeroEndApplyVector S (scalarVector (⟨0,hn⟩ : Fin n) r)).comp
    (polynomialEndMap S t ht).toLinearMap
  let T : Truncated k n→ₗ[k]F k n :=
    (coord (R := k) (⟨0,hn⟩ : Fin n)).smulRight (scalarVector (⟨0,hn⟩ : Fin n) r)
  have hLT : L=T := by
    apply (truncatedBasis k n).ext
    intro j
    change (polynomialEndMap S t ht (truncatedBasis k n j)).val
      (scalarVector (⟨0,hn⟩ : Fin n) r)=
      coord (⟨0,hn⟩ : Fin n) (truncatedBasis k n j) • _
    rw [polynomialEndMap_basis,coord_basis]
    by_cases hj : j=⟨0,hn⟩
    · subst j
      simp
    · rw [if_neg hj,zero_smul]
      change ((t.val)^j.val) (scalarVector (⟨0,hn⟩ : Fin n) r)=0
      rw [hs]
      exact shift_pow_scalarVector_zero hn j.val (fun h => hj (Fin.ext h)) r
  exact DFunLike.congr_fun hLT e

end
end MaoLuKoszulBimodules
