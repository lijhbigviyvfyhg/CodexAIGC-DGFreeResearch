import MaoLuScalarSupport.InternalBimoduleRestriction

universe u v
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : Mon_ C}

def forgetLeftObj (P : Bimod B A) : Bimod (Mon_.trivial C) A where
  X := P.X
  actLeft := (λ_ P.X).hom
  one_actLeft := by
    change 𝟙 (𝟙_ C) ▷ P.X ≫ (λ_ P.X).hom = _
    simp
  left_assoc := by
    change (λ_ (𝟙_ C)).hom ▷ P.X ≫ (λ_ P.X).hom =
      (α_ (𝟙_ C) (𝟙_ C) P.X).hom ≫ (𝟙_ C) ◁ (λ_ P.X).hom ≫ (λ_ P.X).hom
    monoidal_coherence
  actRight := P.actRight
  actRight_one := P.actRight_one
  right_assoc := P.right_assoc
  middle_assoc := by
    change (λ_ P.X).hom ▷ A.X ≫ P.actRight =
      (α_ (𝟙_ C) P.X A.X).hom ≫ (𝟙_ C) ◁ P.actRight ≫ (λ_ P.X).hom
    rw [leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc, Iso.hom_inv_id_assoc]

def forgetLeft : Bimod B A ⥤ Bimod (Mon_.trivial C) A where
  obj := forgetLeftObj
  map f := {
    hom := f.hom
    left_act_hom := (leftUnitor_naturality f.hom).symm
    right_act_hom := f.right_act_hom }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

end DGAlgebra.InternalBimodule
