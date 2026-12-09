import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Adjunction.Limits

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]
  {D : Type u₃} [Category.{v₃} D] [HasColimitsOfShape J D]

theorem preservesColimitsOfShape_of_functorColimit (F : J ⥤ C ⥤ D)
    (c : Cocone F) (hc : IsColimit c) (K : Type u₄) [Category.{v₄} K]
    (hF : ∀ j, PreservesColimitsOfShape K (F.obj j)) : PreservesColimitsOfShape K c.pt := by
  letI : PreservesColimitsOfShape K F.flip :=
    preservesColimitsOfShape_of_evaluation F.flip K (fun j => hF j)
  letI : PreservesColimitsOfShape K (F.flip ⋙ colim) := inferInstance
  let e : c.pt ≅ F.flip ⋙ colim :=
    hc.coconePointUniqueUpToIso (colimit.isColimit F) ≪≫ colimitFlipIsoCompColim F.flip
  exact preservesColimitsOfShape_of_natIso e.symm

end DGAlgebra
