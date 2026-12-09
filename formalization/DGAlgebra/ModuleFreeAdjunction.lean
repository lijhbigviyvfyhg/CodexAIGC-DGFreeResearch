import DGAlgebra.ModuleTensor
import Mathlib.CategoryTheory.Adjunction.Basic

/-! Free internal modules and their adjunction with the underlying-object functor. -/

universe u v
open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [Mon_Class A]
abbrev freeFunctor : C ⥤ Mod_ C A := tensorArgumentFunctor (Mod_.regular A)
def freeUnit (X : C) : X ⟶ ((freeFunctor A).obj X).X :=
  (λ_ X).inv ≫ η[A] ▷ X

@[reassoc]
theorem freeUnit_naturality {X Y : C} (f : X ⟶ Y) :
    freeUnit A X ≫ ((freeFunctor A).map f).hom = f ≫ freeUnit A Y := by
  change ((λ_ X).inv ≫ η[A] ▷ X) ≫ (𝟙 A ⊗ₘ f) = f ≫ ((λ_ Y).inv ≫ η[A] ▷ Y)
  simp only [id_tensorHom, Category.assoc]
  rw [← whisker_exchange, ← leftUnitor_inv_naturality_assoc]

def freeLift {X : C} {M : Mod_ C A} (f : X ⟶ M.X) : (freeFunctor A).obj X ⟶ M :=
  Mod_.Hom.mk' (A ◁ f ≫ γ[A,M.X]) (by
    change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ (A ◁ f ≫ γ[A,M.X]) =
      A ◁ (A ◁ f ≫ γ[A,M.X]) ≫ γ[A,M.X]
    simp only [Category.assoc, whiskerLeft_comp]
    rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
    have hM : (α_ A A M.X).inv ≫ μ[A] ▷ M.X ≫ γ[A,M.X] =
        A ◁ γ[A,M.X] ≫ γ[A,M.X] := (Mod_.assoc_flip M).symm
    rw [hM])

def freeUnlift {X : C} {M : Mod_ C A} (f : (freeFunctor A).obj X ⟶ M) : X ⟶ M.X :=
  freeUnit A X ≫ f.hom

theorem freeUnlift_lift {X : C} {M : Mod_ C A} (f : X ⟶ M.X) :
    freeUnlift A (freeLift A f) = f := by
  change ((λ_ X).inv ≫ η[A] ▷ X) ≫ (A ◁ f ≫ γ[A,M.X]) = f
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  have hM : η[A] ▷ M.X ≫ γ[A,M.X] = (λ_ M.X).hom := Mod_Class.one_smul (M := A) M.X
  rw [hM]
  simp

theorem freeLift_unlift {X : C} {M : Mod_ C A} (f : (freeFunctor A).obj X ⟶ M) :
    freeLift A (freeUnlift A f) = f := by
  apply Mod_.hom_ext
  change A ◁ (((λ_ X).inv ≫ η[A] ▷ X) ≫ f.hom) ≫ γ[A,M.X] = f.hom
  simp only [whiskerLeft_comp, Category.assoc]
  have hf := IsMod_Hom.smul_hom (A := A) (f := f.hom)
  change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ f.hom = A ◁ f.hom ≫ γ[A,M.X] at hf
  rw [Category.assoc] at hf
  rw [← hf, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    Mon_Class.mul_one, triangle_assoc_comp_left_inv_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]


def freeHomEquiv (X : C) (M : Mod_ C A) :
    ((freeFunctor A).obj X ⟶ M) ≃ (X ⟶ M.X) where
  toFun := freeUnlift A
  invFun := freeLift A
  left_inv := freeLift_unlift A
  right_inv := freeUnlift_lift A

def freeAdjunction : freeFunctor A ⊣ Mod_.forget A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv A
      homEquiv_naturality_left_symm := by
        intro X' X M f g
        apply Mod_.hom_ext
        change A ◁ (f ≫ g) ≫ γ[A,M.X] = (𝟙 A ⊗ₘ f) ≫ (A ◁ g ≫ γ[A,M.X])
        simp only [whiskerLeft_comp, id_tensorHom, Category.assoc]
      homEquiv_naturality_right := by
        intro X M N f g
        change freeUnit A X ≫ (f.hom ≫ g.hom) = (freeUnit A X ≫ f.hom) ≫ g.hom
        exact (Category.assoc _ _ _).symm }

instance freeFunctor_isLeftAdjoint : (freeFunctor A).IsLeftAdjoint :=
  (freeAdjunction A).isLeftAdjoint

end DGAlgebra.InternalModule

