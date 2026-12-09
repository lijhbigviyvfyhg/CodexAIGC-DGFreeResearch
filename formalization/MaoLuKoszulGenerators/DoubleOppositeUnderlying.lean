import MaoLuKoszulBidual.OppositeOperators
import MaoLuKoszulFunctors.RegularHomEvaluation

namespace MaoLuKoszulGenerators
open CategoryTheory MonoidalCategory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuKoszulBidual
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The full original left action is recovered after reversing both sides twice. -/
def doubleOppositeUnderlyingIso (M : Bimod A B) :
    (restrictScalars (oppositeInvolution A).inv).obj (rightAsLeft (oppositeBimodule M)) ≅
      leftUnderlying M where
  hom := Mod_.Hom.mk' (𝟙 (leftUnderlying M).X) (by
    change actionMap ((restrictScalars (oppositeInvolution A).inv).obj
      (rightAsLeft (oppositeBimodule M))) ≫ 𝟙 (leftUnderlying M).X =
        A.X ◁ 𝟙 (leftUnderlying M).X ≫ actionMap (leftUnderlying M)
    rw [doubleOppositeRestriction_action,oppositeBimodule_double_action]
    change M.actLeft ≫ 𝟙 M.X = A.X ◁ 𝟙 M.X ≫ M.actLeft
    rw [Category.comp_id,whiskerLeft_id,Category.id_comp])
  inv := Mod_.Hom.mk' (𝟙 (leftUnderlying M).X) (by
    change actionMap (leftUnderlying M) ≫ 𝟙 (leftUnderlying M).X = A.X ◁ 𝟙 (leftUnderlying M).X ≫
      actionMap ((restrictScalars (oppositeInvolution A).inv).obj (rightAsLeft (oppositeBimodule M)))
    rw [doubleOppositeRestriction_action,oppositeBimodule_double_action]
    change M.actLeft ≫ 𝟙 M.X = A.X ◁ 𝟙 M.X ≫ M.actLeft
    rw [Category.comp_id,whiskerLeft_id,Category.id_comp])
  hom_inv_id := Mod_.hom_ext _ _ (Category.id_comp _)
  inv_hom_id := Mod_.hom_ext _ _ (Category.id_comp _)

end
end MaoLuKoszulGenerators
