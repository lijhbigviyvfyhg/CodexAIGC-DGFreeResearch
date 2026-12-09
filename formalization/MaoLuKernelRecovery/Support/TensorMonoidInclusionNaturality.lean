import MaoLuBimoduleBidual.Support.InternalTensorMonoidInclusions

/-! Naturality and interchange of the actual two tensor monoid inclusions. -/

universe u v
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Mon_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

theorem tensorMonoidLeft_naturality {A A' B B' : Mon_ C} (f : A ⟶ A') (g : B ⟶ B') :
    tensorMonoidLeft A B ≫ (f ⊗ₘ g) = f ≫ tensorMonoidLeft A' B' := by
  apply (Mon_.forget C).map_injective
  change ((ρ_ A.X).inv ≫ (𝟙 A.X ⊗ₘ η[B.X])) ≫ (f.hom ⊗ₘ g.hom) =
    f.hom ≫ ((ρ_ A'.X).inv ≫ (𝟙 A'.X ⊗ₘ η[B'.X]))
  rw [Category.assoc, ← tensor_comp, Category.id_comp, IsMon_Hom.one_hom,
    tensorHom_def, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc, id_tensorHom]

theorem tensorMonoidRight_naturality {A A' B B' : Mon_ C} (f : A ⟶ A') (g : B ⟶ B') :
    tensorMonoidRight A B ≫ (f ⊗ₘ g) = g ≫ tensorMonoidRight A' B' := by
  apply (Mon_.forget C).map_injective
  change ((λ_ B.X).inv ≫ (η[A.X] ⊗ₘ 𝟙 B.X)) ≫ (f.hom ⊗ₘ g.hom) =
    g.hom ≫ ((λ_ B'.X).inv ≫ (η[A'.X] ⊗ₘ 𝟙 B'.X))
  rw [Category.assoc, ← tensor_comp, Category.id_comp, IsMon_Hom.one_hom,
    tensorHom_def', ← Category.assoc, ← leftUnitor_inv_naturality, Category.assoc, tensorHom_id]

theorem tensorMonoidLeft_braiding (A B : Mon_ C) :
    tensorMonoidLeft A B ≫ (β_ A B).hom = tensorMonoidRight B A := by
  apply (Mon_.forget C).map_injective
  change ((ρ_ A.X).inv ≫ (𝟙 A.X ⊗ₘ η[B.X])) ≫ (β_ A.X B.X).hom =
    (λ_ A.X).inv ≫ (η[B.X] ⊗ₘ 𝟙 A.X)
  rw [id_tensorHom, tensorHom_id, Category.assoc, braiding_naturality_right,
    braiding_tensorUnit_right, ← Category.assoc, Iso.inv_hom_id_assoc]

theorem tensorMonoidRight_braiding (A B : Mon_ C) :
    tensorMonoidRight A B ≫ (β_ A B).hom = tensorMonoidLeft B A := by
  apply (cancel_mono (β_ B A).hom).1
  rw [Category.assoc, SymmetricCategory.symmetry, Category.comp_id, tensorMonoidLeft_braiding]

end DGAlgebra.InternalModule
