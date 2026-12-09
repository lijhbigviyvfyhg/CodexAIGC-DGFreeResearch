import MaoLuExplicitLifts.SemilinearCoordinates

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory
noncomputable section
variable {R : Type} [CommRing R]

@[simp] theorem triangular1_comp_apply (a b u v : R) (x : PaperAlgebra R) :
    triangular1 a b (triangular1 u v x) = triangular1 (a*u) (u^2*b+a*v) x :=
  DFunLike.congr_fun (triangular1_comp a b u v) x

@[simp] theorem triangular2_comp_apply (a b c u v w : R) (x : PaperAlgebra R) :
    triangular2 a b c (triangular2 u v w x) =
      triangular2 (a*u) (u^2*b+a*v) (u^3*c+2*u*v*b+a*w) x :=
  DFunLike.congr_fun (triangular2_comp a b c u v w) x

@[simp] theorem triangular1_one_apply (x : PaperAlgebra R) : triangular1 1 0 x = x :=
  DFunLike.congr_fun triangular1_one x

@[simp] theorem triangular2_one_apply (x : PaperAlgebra R) : triangular2 1 0 0 x = x :=
  DFunLike.congr_fun triangular2_one x

theorem triangularVector1_comp (a b u v : R) (z : F R 3) :
    triangularVector1 a b (triangularVector1 u v z) =
      triangularVector1 (a*u) (u^2*b+a*v) z := by
  funext i
  fin_cases i <;> simp [triangularVector1, triangularVector1Fun, map_add, map_smul,
    smul_add, smul_smul, add_smul] <;> module

theorem triangularVector2_comp (a b c u v w : R) (z : F R 4) :
    triangularVector2 a b c (triangularVector2 u v w z) =
      triangularVector2 (a*u) (u^2*b+a*v) (u^3*c+2*u*v*b+a*w) z := by
  funext i
  fin_cases i <;> simp [triangularVector2, triangularVector2Fun, map_add, map_smul,
    smul_add, smul_smul, add_smul] <;> module

@[simp] theorem triangularVector1_one (z : F R 3) : triangularVector1 1 0 z = z := by
  funext i
  fin_cases i <;> simp [triangularVector1, triangularVector1Fun]

@[simp] theorem triangularVector2_one (z : F R 4) : triangularVector2 1 0 0 z = z := by
  funext i
  fin_cases i <;> simp [triangularVector2, triangularVector2Fun]

end
end MaoLuExplicitLifts
