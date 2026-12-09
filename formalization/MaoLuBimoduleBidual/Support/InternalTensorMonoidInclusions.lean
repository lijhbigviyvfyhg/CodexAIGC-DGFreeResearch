import MaoLuBimoduleBidual.Support.InternalModuleTensorJoin

/-! The two canonical inclusions into a tensor product of internal monoids. -/

universe u v
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Mon_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

def tensorMonoidUnit (A : Mon_ C) : 𝟙_ (Mon_ C) ⟶ A :=
  Mon_.Hom.mk' η[A.X] (by simp) (by simp [unitors_equal])

theorem tensorMonoidUnit_hom (A : Mon_ C) : (tensorMonoidUnit A).hom = η[A.X] := rfl

def tensorMonoidLeft (A B : Mon_ C) : A ⟶ A ⊗ B :=
  (ρ_ A).inv ≫ (𝟙 A ⊗ₘ tensorMonoidUnit B)

def tensorMonoidRight (A B : Mon_ C) : B ⟶ A ⊗ B :=
  (λ_ B).inv ≫ (tensorMonoidUnit A ⊗ₘ 𝟙 B)

theorem tensorMonoidLeft_hom (A B : Mon_ C) :
    (tensorMonoidLeft A B).hom = (ρ_ A.X).inv ≫ A.X ◁ η[B.X] := by
  change (ρ_ A.X).inv ≫ (𝟙 A.X ⊗ₘ η[B.X]) = _
  rw [id_tensorHom]

theorem tensorMonoidRight_hom (A B : Mon_ C) :
    (tensorMonoidRight A B).hom = (λ_ B.X).inv ≫ η[A.X] ▷ B.X := by
  change (λ_ B.X).inv ≫ (η[A.X] ⊗ₘ 𝟙 B.X) = _
  rw [tensorHom_id]

theorem tensorMonoidLeftRight_mul (A B : Mon_ C) :
    ((tensorMonoidLeft A B).hom ⊗ₘ (tensorMonoidRight A B).hom) ≫
      μ[(A ⊗ B).X] = 𝟙 (A.X ⊗ B.X) := by
  change (((ρ_ A.X).inv ≫ (𝟙 A.X ⊗ₘ η[B.X])) ⊗ₘ
    ((λ_ B.X).inv ≫ (η[A.X] ⊗ₘ 𝟙 B.X))) ≫
      (tensorμ A.X B.X A.X B.X ≫ (μ[A.X] ⊗ₘ μ[B.X])) = _
  rw [tensor_comp, Category.assoc, tensorμ_natural_assoc, ← tensor_comp]
  simp only [Mon_Class.mul_one_hom, Mon_Class.one_mul_hom, Category.comp_id]
  dsimp only [tensorμ]
  rw [braiding_tensorUnit_left]
  monoidal

theorem tensorMonoidRightLeft_mul (A B : Mon_ C) :
    ((tensorMonoidRight A B).hom ⊗ₘ (tensorMonoidLeft A B).hom) ≫
      μ[(A ⊗ B).X] = (β_ B.X A.X).hom := by
  change (((λ_ B.X).inv ≫ (η[A.X] ⊗ₘ 𝟙 B.X)) ⊗ₘ
    ((ρ_ A.X).inv ≫ (𝟙 A.X ⊗ₘ η[B.X]))) ≫
      (tensorμ A.X B.X A.X B.X ≫ (μ[A.X] ⊗ₘ μ[B.X])) = _
  rw [tensor_comp, Category.assoc, tensorμ_natural_assoc, ← tensor_comp]
  simp only [Mon_Class.mul_one_hom, Mon_Class.one_mul_hom, Category.comp_id]
  dsimp only [tensorμ]
  monoidal

end DGAlgebra.InternalModule
