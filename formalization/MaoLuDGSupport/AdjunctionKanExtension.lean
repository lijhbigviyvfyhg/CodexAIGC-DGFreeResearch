import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Functor.KanExtension.Basic

/-! A right adjoint computes left Kan extensions along its left adjoint. -/

universe u₁ u₂ u₃ v₁ v₂ v₃
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {C : Type u₁} {D : Type u₂} {H : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} H]
  {L : C ⥤ D} {S : D ⥤ C} (adj : L ⊣ S) (F : C ⥤ H)

def adjunctionLeftKanUnit : F ⟶ L ⋙ (S ⋙ F) :=
  (adj.whiskerLeft H).unit.app F

instance adjunction_isLeftKanExtension :
    (S ⋙ F).IsLeftKanExtension (adjunctionLeftKanUnit adj F) where
  nonempty_isUniversal := ⟨mkInitialOfLeftAdjoint _ (adj.whiskerLeft H) F⟩

def adjunctionRightKanCounit (F' : D ⥤ H) : S ⋙ (L ⋙ F') ⟶ F' :=
  (adj.whiskerLeft H).counit.app F'

instance adjunction_isRightKanExtension (F' : D ⥤ H) :
    (L ⋙ F').IsRightKanExtension (adjunctionRightKanCounit adj F') where
  nonempty_isUniversal := ⟨mkTerminalOfRightAdjoint _ (adj.whiskerLeft H) F'⟩

end DGAlgebra
