import MaoLuBimoduleBidual.Support.InternalTensorMonoidInclusions

/-! Restricting a tensor-product action recovers two commuting actions. -/

universe u v
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra.InternalModule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
theorem tensorRestrictedActions_comp {S T P X : C} [Mon_Class P] [Mod_Class P X]
    (f : S ⟶ P) (g : T ⟶ P) :
    (α_ S T X).hom ≫ S ◁ (g ▷ X ≫ γ[P,X]) ≫ (f ▷ X ≫ γ[P,X]) =
      (((f ⊗ₘ g) ≫ μ[P]) ▷ X) ≫ γ[P,X] := by
  calc
    _ = (α_ S T X).hom ≫ S ◁ (g ▷ X) ≫
        (S ◁ γ[P,X] ≫ f ▷ X) ≫ γ[P,X] := by monoidal
    _ = (α_ S T X).hom ≫ S ◁ (g ▷ X) ≫
        (f ▷ (P ⊗ X) ≫ P ◁ γ[P,X]) ≫ γ[P,X] := by rw [whisker_exchange]
    _ = ((f ⊗ₘ g) ▷ X) ≫ (α_ P P X).hom ≫ P ◁ γ[P,X] ≫ γ[P,X] := by
      rw [tensorHom_def']; monoidal
    _ = ((f ⊗ₘ g) ▷ X) ≫ (μ[P] ▷ X ≫ γ[P,X]) :=
      congrArg (fun k => ((f ⊗ₘ g) ▷ X) ≫ k) (Mod_Class.mul_smul (M := P) X).symm
    _ = _ := by rw [comp_whiskerRight, Category.assoc]

def tensorRestrictLeft (A B : Mon_ C) (M : Mod_ C (A ⊗ B).X) : Mod_ C A.X :=
  (Mod_.comap (tensorMonoidLeft A B).hom).obj M

def tensorRestrictRight (A B : Mon_ C) (M : Mod_ C (A ⊗ B).X) : Mod_ C B.X :=
  (Mod_.comap (tensorMonoidRight A B).hom).obj M

theorem tensorRestrict_join (A B : Mon_ C) (M : Mod_ C (A ⊗ B).X) :
    tensorJoinAction (tensorRestrictLeft A B M).mod.smul
      (tensorRestrictRight A B M).mod.smul = M.mod.smul := by
  change (α_ A.X B.X M.X).hom ≫
    A.X ◁ ((tensorMonoidRight A B).hom ▷ M.X ≫ M.mod.smul) ≫
      ((tensorMonoidLeft A B).hom ▷ M.X ≫ M.mod.smul) = M.mod.smul
  rw [tensorRestrictedActions_comp, tensorMonoidLeftRight_mul, id_whiskerRight, Category.id_comp]

theorem tensorRestrict_commute (A B : Mon_ C) (M : Mod_ C (A ⊗ B).X) :
    (α_ B.X A.X M.X).hom ≫ B.X ◁ (tensorRestrictLeft A B M).mod.smul ≫
      (tensorRestrictRight A B M).mod.smul =
        (β_ B.X A.X).hom ▷ M.X ≫ (α_ A.X B.X M.X).hom ≫
          A.X ◁ (tensorRestrictRight A B M).mod.smul ≫ (tensorRestrictLeft A B M).mod.smul := by
  change (α_ B.X A.X M.X).hom ≫
    B.X ◁ ((tensorMonoidLeft A B).hom ▷ M.X ≫ M.mod.smul) ≫
      ((tensorMonoidRight A B).hom ▷ M.X ≫ M.mod.smul) =
        (β_ B.X A.X).hom ▷ M.X ≫
          tensorJoinAction (tensorRestrictLeft A B M).mod.smul (tensorRestrictRight A B M).mod.smul
  rw [tensorRestrictedActions_comp, tensorMonoidRightLeft_mul, tensorRestrict_join]

theorem tensorJoinAction_restrictLeft (A B : Mon_ C) {X : C}
    (a : A.X ⊗ X ⟶ X) (b : B.X ⊗ X ⟶ X)
    (hb : η[B.X] ▷ X ≫ b = (λ_ X).hom) :
    (tensorMonoidLeft A B).hom ▷ X ≫ tensorJoinAction a b = a := by
  rw [tensorMonoidLeft_hom]
  calc
    _ = 𝟙 _ ⊗≫ A.X ◁ (η[B.X] ▷ X ≫ b) ⊗≫ a := by
      dsimp only [tensorJoinAction]; monoidal
    _ = 𝟙 _ ⊗≫ A.X ◁ (λ_ X).hom ⊗≫ a := by rw [hb]
    _ = _ := by monoidal

theorem tensorJoinAction_restrictRight (A B : Mon_ C) {X : C}
    (a : A.X ⊗ X ⟶ X) (b : B.X ⊗ X ⟶ X)
    (ha : η[A.X] ▷ X ≫ a = (λ_ X).hom) :
    (tensorMonoidRight A B).hom ▷ X ≫ tensorJoinAction a b = b := by
  rw [tensorMonoidRight_hom]
  calc
    _ = 𝟙 _ ⊗≫ (η[A.X] ▷ (B.X ⊗ X)) ⊗≫ A.X ◁ b ⊗≫ a := by
      dsimp only [tensorJoinAction]; monoidal
    _ = (λ_ (B.X ⊗ X)).inv ≫ (η[A.X] ▷ (B.X ⊗ X) ≫ A.X ◁ b) ≫ a := by monoidal
    _ = (λ_ (B.X ⊗ X)).inv ≫ ((𝟙_ C) ◁ b ≫ η[A.X] ▷ X) ≫ a := by
      rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (𝟙_ C) ◁ b ⊗≫ (η[A.X] ▷ X ≫ a) := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C) ◁ b ⊗≫ (λ_ X).hom := by rw [ha]
    _ = _ := by monoidal

omit [BraidedCategory C] in
theorem tensorJoinAction_hom {A B X Y : C}
    (a : A ⊗ X ⟶ X) (b : B ⊗ X ⟶ X)
    (a' : A ⊗ Y ⟶ Y) (b' : B ⊗ Y ⟶ Y) (f : X ⟶ Y)
    (ha : a ≫ f = A ◁ f ≫ a') (hb : b ≫ f = B ◁ f ≫ b') :
    tensorJoinAction a b ≫ f = (A ⊗ B) ◁ f ≫ tensorJoinAction a' b' := by
  dsimp only [tensorJoinAction]
  rw [Category.assoc, Category.assoc, ha, ← Category.assoc (A ◁ b),
    ← whiskerLeft_comp, hb, whiskerLeft_comp, associator_naturality_right_assoc]
  simp only [Category.assoc]

end DGAlgebra.InternalModule
