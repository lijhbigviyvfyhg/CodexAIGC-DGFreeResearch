import MaoLuCentralBimod.ShiftClasses

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuConstantModules
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem central_right_action (M : LeftModule (constantAlgebra (R := R) S)) :
    (centralBimodule M).actRight =
      (β_ M.X (constantAlgebra (R := R) S).X).hom ≫ actionMap M := by
  change (β_ M.X (constantAlgebra (R := R) S).X).hom ≫
      ((envelopingRightMap (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).hom ▷ M.X) ≫
        ((envelopingFold (R := R) (S := S)).hom ▷ M.X) ≫ actionMap M = _
  rw [←comp_whiskerRight_assoc,fold_right_hom]
  have hi : (𝟙 (constantAlgebra (R := R) S).X ▷ M.X) ≫ actionMap M = actionMap M :=
    (congrArg (fun t => t ≫ actionMap M)
      (MonoidalCategory.id_whiskerRight (constantAlgebra (R := R) S).X M.X)).trans
        (Category.id_comp _)
  exact congrArg (fun t => (β_ M.X (constantAlgebra (R := R) S).X).hom ≫ t) hi

theorem central_left_scalar (M : LeftModule (constantAlgebra (R := R) S))
    (q : ℤ) (s : S) (m : M.X.X q) :
    (centralBimodule M).actLeft.f q
      (tmul (constantAlgebra (R := R) S).X M.X 0 q q (zero_add q) (scalarElement s) m) =
      scalarLinear M q s m := by
  rw [central_left_action]
  rfl

theorem central_right_scalar (M : LeftModule (constantAlgebra (R := R) S))
    (q : ℤ) (s : S) (m : M.X.X q) :
    (centralBimodule M).actRight.f q
      (tmul M.X (constantAlgebra (R := R) S).X q 0 q (add_zero q) m (scalarElement s)) =
      scalarLinear M q s m := by
  rw [central_right_action]
  change (actionMap M).f q ((braidMap M.X (constantAlgebra (R := R) S).X).f q
    (tmul M.X (constantAlgebra (R := R) S).X q 0 q (add_zero q) m (scalarElement s))) = _
  rw [braidMap_tmul]
  simp only [mul_zero,Int.negOnePow_zero,one_smul]
  rfl

end
end MaoLuCentralBimod
