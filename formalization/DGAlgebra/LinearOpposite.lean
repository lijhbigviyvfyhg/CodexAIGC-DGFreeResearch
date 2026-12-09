import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.Algebra.Module.TransferInstance

/-! Opposite categories inherit base-ring linearity. -/

universe w v u

open CategoryTheory

noncomputable section

namespace DGAlgebra

instance oppositeLinear (R : Type w) [Semiring R] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear R C] : Linear R Cᵒᵖ where
  homModule X Y := (show (X ⟶ Y) ≃+ (Y.unop ⟶ X.unop) from
    { toEquiv := opEquiv X Y
      map_add' := fun _ _ => rfl }).module R
  smul_comp _ _ _ r f g := by
    apply Quiver.Hom.unop_inj
    change g.unop ≫ (r • f.unop) = r • (g.unop ≫ f.unop)
    exact Linear.comp_smul _ _ _ _ _ _
  comp_smul _ _ _ f r g := by
    apply Quiver.Hom.unop_inj
    change (r • g.unop) ≫ f.unop = r • (g.unop ≫ f.unop)
    exact Linear.smul_comp _ _ _ _ _ _

end DGAlgebra
