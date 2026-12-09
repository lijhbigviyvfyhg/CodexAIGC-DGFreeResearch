import MaoLuExplicitLifts.BaseIntertwiners

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory DGAlgebra
open MaoLuInvariants
noncomputable section
variable {k : Type} [Field k]

@[simp] theorem zeroEndPresentation1_root :
    zeroEndPresentation1 k (root k 3) = shift1 k :=
  polynomialEndMap_root (semiFree1 k) (shift1 k) shift1_cube

@[simp] theorem zeroEndPresentation2_root :
    zeroEndPresentation2 k (root k 4) = shift2 k :=
  polynomialEndMap_root (semiFree2 k) (shift2 k) shift2_fourth

theorem originalScalarIntertwines1 (a b : k) (s : Truncated k 3) (v : F k 3) :
    triangularVector1 a b ((zeroEndPresentation1 k (subst3 a b s)).val v) =
      (zeroEndPresentation1 k s).val (triangularVector1 a b v) := by
  let ρ := (zeroEndBaseRepresentation (semiFree1 k)).comp (zeroEndPresentation1 k).toAlgHom
  have hroot : ∀ v, triangularVector1 a b ((ρ.comp (subst3 a b)) (root k 3) v) =
      ρ (root k 3) (triangularVector1 a b v) := by
    intro z
    change triangularVector1 a b ((zeroEndPresentation1 k (subst3 a b (root k 3))).val z) =
      (zeroEndPresentation1 k (root k 3)).val (triangularVector1 a b z)
    rw [subst3_root, parameter3, map_add, map_smul, map_smul, map_pow, zeroEndPresentation1_root]
    change triangularVector1 a b (a • shift k 3 z + b • ((shift k 3)^2) z) =
      shift k 3 (triangularVector1 a b z)
    exact triangularVector1_intertwines_shift a b z
  exact truncated_intertwining_of_root (ρ.comp (subst3 a b)) ρ (triangularVector1 a b) hroot s v

theorem originalScalarIntertwines2 (a b c : k) (s : Truncated k 4) (v : F k 4) :
    triangularVector2 a b c ((zeroEndPresentation2 k (subst4 a b c s)).val v) =
      (zeroEndPresentation2 k s).val (triangularVector2 a b c v) := by
  let ρ := (zeroEndBaseRepresentation (semiFree2 k)).comp (zeroEndPresentation2 k).toAlgHom
  have hroot : ∀ v, triangularVector2 a b c ((ρ.comp (subst4 a b c)) (root k 4) v) =
      ρ (root k 4) (triangularVector2 a b c v) := by
    intro z
    change triangularVector2 a b c ((zeroEndPresentation2 k (subst4 a b c (root k 4))).val z) =
      (zeroEndPresentation2 k (root k 4)).val (triangularVector2 a b c z)
    rw [subst4_root, parameter4, map_add, map_add, map_smul, map_smul, map_smul,
      map_pow, map_pow, zeroEndPresentation2_root]
    change triangularVector2 a b c
      (a • shift k 4 z + b • ((shift k 4)^2) z + c • ((shift k 4)^3) z) =
      shift k 4 (triangularVector2 a b c z)
    exact triangularVector2_intertwines_shift a b c z
  exact truncated_intertwining_of_root (ρ.comp (subst4 a b c)) ρ (triangularVector2 a b c) hroot s v

end
end MaoLuExplicitLifts
