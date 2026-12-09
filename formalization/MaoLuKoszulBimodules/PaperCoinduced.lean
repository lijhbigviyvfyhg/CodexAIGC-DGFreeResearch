import MaoLuKoszulBimodules.CoinducedCoordinates

namespace MaoLuKoszulBimodules
open Module CategoryTheory HomologicalComplex MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
noncomputable section
variable {k : Type} [CommRing k] [Nontrivial k]
variable {D : DGData k} {n : ℕ}

theorem resolutionCoinduced_basis_of_shift
    (S : FiniteSemiFree D n) (t : zeroEnd S) (ht : t^n=0)
    (hs : t.val=shift k n) (hn : 0<n) (q : ℤ)
    (v : (resolutionOrdinaryComplex S (polynomialEndMap S t ht)).X q) (j : Fin n) :
    (resolutionCoinduced S (polynomialEndMap S t ht) ⟨0,hn⟩ q v
      (truncatedBasis k n j)).val=v.val j := by
  rw [resolutionCoinduced_apply,truncatedBasis_apply,map_pow,polynomialEndMap_root]
  change ((t.val^j.val) v.val) ⟨0,hn⟩=v.val j
  rw [hs,shift_pow]
  simp only [Fin.val_mk,zero_add,dif_pos j.isLt]

theorem paperExtComponent1_bijective (q : ℤ) :
    Function.Bijective
      (resolutionCoinduced (semiFree1 k) (zeroEndPresentation1 k).toAlgHom 0 q) := by
  apply resolutionCoinduced_bijective_of_basis
  exact resolutionCoinduced_basis_of_shift (semiFree1 k) (shift1 k) shift1_cube
    rfl (by decide) q

theorem paperExtComponent2_bijective (q : ℤ) :
    Function.Bijective
      (resolutionCoinduced (semiFree2 k) (zeroEndPresentation2 k).toAlgHom 0 q) := by
  apply resolutionCoinduced_bijective_of_basis
  exact resolutionCoinduced_basis_of_shift (semiFree2 k) (shift2 k) shift2_fourth
    rfl (by decide) q

def paperExtComponentIso1 (q : ℤ) :
    (paperExtComplex1 k).X q≅
      (ModuleCat.coextendScalars (algebraMap k (Truncated k 3))).obj
        (ModuleCat.of k (zAlgPiece k q)) :=
  (LinearEquiv.ofBijective
    (resolutionCoinduced (semiFree1 k) (zeroEndPresentation1 k).toAlgHom 0 q).hom
    (paperExtComponent1_bijective q)).toModuleIso

def paperExtComponentIso2 (q : ℤ) :
    (paperExtComplex2 k).X q≅
      (ModuleCat.coextendScalars (algebraMap k (Truncated k 4))).obj
        (ModuleCat.of k (zAlgPiece k q)) :=
  (LinearEquiv.ofBijective
    (resolutionCoinduced (semiFree2 k) (zeroEndPresentation2 k).toAlgHom 0 q).hom
    (paperExtComponent2_bijective q)).toModuleIso

end
end MaoLuKoszulBimodules
