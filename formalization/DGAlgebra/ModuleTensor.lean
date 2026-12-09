import DGAlgebra.Modules

/-! Right tensoring of internal left modules, used for DG shifts and cylinders. -/

universe u v

open CategoryTheory MonoidalCategory
open scoped Mon_Class Mod_Class

noncomputable section

namespace DGAlgebra.InternalModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [Mon_Class A]

def rightTensor (M : Mod_ C A) (X : C) : Mod_ C A where
  X := M.X ⊗ X
  mod := {
    smul := (α_ A M.X X).inv ≫ γ[A,M.X] ▷ X
    one_smul' := by
      have hunit : η ▷ M.X ≫ γ[A,M.X] = (λ_ M.X).hom :=
        Mod_Class.one_smul (M := A) M.X
      change η ▷ (M.X ⊗ X) ≫ ((α_ A M.X X).inv ≫ γ[A,M.X] ▷ X) =
        (λ_ (M.X ⊗ X)).hom
      rw [← Category.assoc, associator_inv_naturality_left, Category.assoc,
        ← comp_whiskerRight, hunit, ← leftUnitor_tensor_hom]
    mul_smul' := by
      have hmul : μ ▷ M.X ≫ γ[A,M.X] =
          (α_ A A M.X).hom ≫ A ◁ γ[A,M.X] ≫ γ[A,M.X] :=
        Mod_Class.mul_smul (M := A) M.X
      change μ ▷ (M.X ⊗ X) ≫ ((α_ A M.X X).inv ≫ γ[A,M.X] ▷ X) =
        (α_ A A (M.X ⊗ X)).hom ≫
          A ◁ ((α_ A M.X X).inv ≫ γ[A,M.X] ▷ X) ≫
            (α_ A M.X X).inv ≫ γ[A,M.X] ▷ X
      rw [← Category.assoc, associator_inv_naturality_left, Category.assoc,
        ← comp_whiskerRight, hmul]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      rw [associator_inv_naturality_middle_assoc]
      change (α_ (A ⊗ A) M.X X).inv ≫ (α_ A A M.X).hom ▷ X ≫
        (A ◁ γ[A,M.X]) ▷ X ≫ γ[A,M.X] ▷ X =
        (α_ A A (M.X ⊗ X)).hom ≫ A ◁ (α_ A M.X X).inv ≫
          (α_ A (A ⊗ M.X) X).inv ≫ (A ◁ γ[A,M.X]) ▷ X ≫ γ[A,M.X] ▷ X
      rw [pentagon_hom_inv_inv_inv_hom_assoc] }

def rightTensorMap {M N : Mod_ C A} {X Y : C} (f : M ⟶ N) (g : X ⟶ Y) :
    rightTensor M X ⟶ rightTensor N Y :=
  Mod_.Hom.mk' (f.hom ⊗ₘ g) (by
    have hf : γ[A,M.X] ≫ f.hom = (A ◁ f.hom) ≫ γ[A,N.X] :=
      IsMod_Hom.smul_hom (A := A) (f := f.hom)
    change ((α_ A M.X X).inv ≫ γ[A,M.X] ▷ X) ≫ (f.hom ⊗ₘ g) =
      A ◁ (f.hom ⊗ₘ g) ≫ (α_ A N.X Y).inv ≫ γ[A,N.X] ▷ Y
    simp only [tensorHom_def, whiskerLeft_comp, Category.assoc]
    rw [← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc,
      ← whisker_exchange, ← associator_inv_naturality_middle_assoc,
      ← associator_inv_naturality_right_assoc])

def rightTensorFunctor (X : C) : Mod_ C A ⥤ Mod_ C A where
  obj M := rightTensor M X
  map f := rightTensorMap f (𝟙 X)
  map_id M := by
    apply Mod_.hom_ext
    change (𝟙 M.X) ⊗ₘ (𝟙 X) = 𝟙 _
    simp
  map_comp f g := by
    apply Mod_.hom_ext
    change (f.hom ≫ g.hom) ⊗ₘ (𝟙 X) = (f.hom ⊗ₘ 𝟙 X) ≫ (g.hom ⊗ₘ 𝟙 X)
    simp

def tensorArgumentFunctor (M : Mod_ C A) : C ⥤ Mod_ C A where
  obj X := rightTensor M X
  map f := rightTensorMap (𝟙 M) f
  map_id X := by
    apply Mod_.hom_ext
    change (𝟙 M.X) ⊗ₘ (𝟙 X) = 𝟙 _
    simp
  map_comp f g := by
    apply Mod_.hom_ext
    change (𝟙 M.X) ⊗ₘ (f ≫ g) = ((𝟙 M.X) ⊗ₘ f) ≫ ((𝟙 M.X) ⊗ₘ g)
    simp

def isoOfUnderlyingIso {M N : Mod_ C A} (e : M.X ≅ N.X) [IsMod_Hom A e.hom] : M ≅ N where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := Mod_.hom_ext _ _ e.hom_inv_id
  inv_hom_id := Mod_.hom_ext _ _ e.inv_hom_id

def rightTensorUnitIso (M : Mod_ C A) : rightTensor M (𝟙_ C) ≅ M := by
  letI : Mod_Class A (M.X ⊗ 𝟙_ C) := (rightTensor M (𝟙_ C)).mod
  letI : IsMod_Hom A (ρ_ M.X).hom := ⟨by
    change ((α_ A M.X (𝟙_ C)).inv ≫ γ[A,M.X] ▷ (𝟙_ C)) ≫ (ρ_ M.X).hom =
      A ◁ (ρ_ M.X).hom ≫ γ[A,M.X]
    have h : γ[A,M.X] ▷ (𝟙_ C) ≫ (ρ_ M.X).hom =
        (ρ_ (A ⊗ M.X)).hom ≫ γ[A,M.X] := rightUnitor_naturality γ[A,M.X]
    rw [Category.assoc, h, ← whiskerLeft_rightUnitor_assoc]⟩
  exact isoOfUnderlyingIso (ρ_ M.X)

def rightTensorAssocIso (M : Mod_ C A) (X Y : C) :
    rightTensor (rightTensor M X) Y ≅ rightTensor M (X ⊗ Y) := by
  letI : Mod_Class A ((M.X ⊗ X) ⊗ Y) := (rightTensor (rightTensor M X) Y).mod
  letI : Mod_Class A (M.X ⊗ (X ⊗ Y)) := (rightTensor M (X ⊗ Y)).mod
  letI : IsMod_Hom A (α_ M.X X Y).hom := ⟨by
    change ((α_ A (M.X ⊗ X) Y).inv ≫
      ((α_ A M.X X).inv ≫ γ[A,M.X] ▷ X) ▷ Y) ≫ (α_ M.X X Y).hom =
        A ◁ (α_ M.X X Y).hom ≫ (α_ A M.X (X ⊗ Y)).inv ≫ γ[A,M.X] ▷ (X ⊗ Y)
    have h : γ[A,M.X] ▷ X ▷ Y ≫ (α_ M.X X Y).hom =
        (α_ (A ⊗ M.X) X Y).hom ≫ γ[A,M.X] ▷ (X ⊗ Y) :=
      associator_naturality_left γ[A,M.X] X Y
    simp only [comp_whiskerRight, Category.assoc]
    rw [h, pentagon_inv_inv_hom_hom_inv_assoc]⟩
  exact isoOfUnderlyingIso (α_ M.X X Y)

end DGAlgebra.InternalModule
