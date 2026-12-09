import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Products.Basic

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄
open CategoryTheory
namespace DGAlgebra
variable {C₁ : Type u₁} {D₁ : Type u₂} {C₂ : Type u₃} {D₂ : Type u₄}
  [Category.{v₁} C₁] [Category.{v₂} D₁] [Category.{v₃} C₂] [Category.{v₄} D₂]
  {F₁ : C₁ ⥤ D₁} {G₁ : D₁ ⥤ C₁} {F₂ : C₂ ⥤ D₂} {G₂ : D₂ ⥤ C₂}

def productAdjunction (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) :
    F₁.prod F₂ ⊣ G₁.prod G₂ where
  unit := NatTrans.prod adj₁.unit adj₂.unit
  counit := NatTrans.prod adj₁.counit adj₂.counit
  left_triangle_components X := _root_.Prod.ext
    (adj₁.left_triangle_components X.1) (adj₂.left_triangle_components X.2)
  right_triangle_components Y := _root_.Prod.ext
    (adj₁.right_triangle_components Y.1) (adj₂.right_triangle_components Y.2)

end DGAlgebra
