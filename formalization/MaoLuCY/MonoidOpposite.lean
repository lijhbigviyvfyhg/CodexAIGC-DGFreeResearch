import Mathlib.CategoryTheory.Monoidal.Opposite.Mon_

namespace MaoLuCY
open CategoryTheory MonoidalCategory MonoidalOpposite
noncomputable section
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

def braidedOpposite (A : Mon_ C) : Mon_ C :=
  (Functor.mapMon (unmopFunctor C)).obj ((Mon_Class.mopEquiv C).functor.obj A)

def monoidUnit (A : Mon_ C) : 𝟙_ C ⟶ A.X := @Mon_Class.one _ _ _ A.X A.mon

theorem braidedOpposite_unit (A : Mon_ C) :
    monoidUnit (braidedOpposite A)=monoidUnit A := by
  change 𝟙 _ ≫ monoidUnit A=_
  exact Category.id_comp _

theorem monoidUnit_tensor (A B : Mon_ C) :
    monoidUnit (A ⊗ B)=(λ_ (𝟙_ C)).inv ≫ (monoidUnit A ⊗ₘ monoidUnit B) := rfl

theorem braidedOpposite_tensor_unit (A B : Mon_ C) :
    monoidUnit (braidedOpposite (A ⊗ B))=monoidUnit (braidedOpposite A ⊗ braidedOpposite B) := by
  rw [braidedOpposite_unit,monoidUnit_tensor,monoidUnit_tensor,
    braidedOpposite_unit,braidedOpposite_unit]

theorem selfTensorUnit_braid (A : Mon_ C) :
    ((λ_ (𝟙_ C)).inv ≫ (monoidUnit A ⊗ₘ monoidUnit A)) ≫ (β_ A.X A.X).hom=
      (λ_ (𝟙_ C)).inv ≫ (monoidUnit A ⊗ₘ monoidUnit A) := by
  rw [Category.assoc,BraidedCategory.braiding_naturality,braiding_tensorUnit_left]
  simp only [← Category.assoc,Iso.inv_hom_id,Category.id_comp]
  rw [unitors_inv_equal]

end
end MaoLuCY
