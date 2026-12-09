import MaoLuCentralBimod.ScalarEnd

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory Limits MaoLuTwistFaithful
noncomputable section
universe u v
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasCoequalizers V]
variable [∀ X : V, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
variable [∀ X : V, PreservesColimitsOfSize.{0,0} (tensorRight X)]
variable {A B C : Mon_ V} (M : Bimod A B) (N : Bimod B C)

theorem tensor_left_element (a : 𝟙_ V ⟶ A.X) :
    coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) ≫
      (leftElementAction A C a).app (M.tensorBimod N) =
    ((leftElementAction A B a).app M ▷ N.X) ≫ coequalizer.π _ _ := by
  change coequalizer.π _ _ ≫ (λ_ _).inv ≫ a ▷ _ ≫ Bimod.TensorBimod.actLeft M N = _
  rw [leftUnitor_inv_naturality_assoc,whisker_exchange_assoc,
    Bimod.TensorBimod.whiskerLeft_π_actLeft]
  change (λ_ (M.X ⊗ N.X)).inv ≫ a ▷ (M.X ⊗ N.X) ≫
      (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫ coequalizer.π _ _ = _
  rw [associator_inv_naturality_left_assoc]
  simp only [leftElementAction,comp_whiskerRight,Category.assoc]
  monoidal

theorem tensor_right_element (c : 𝟙_ V ⟶ C.X) :
    coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) ≫
      (rightElementAction A C c).app (M.tensorBimod N) =
    (M.X ◁ (rightElementAction B C c).app N) ≫ coequalizer.π _ _ := by
  change coequalizer.π _ _ ≫ (ρ_ _).inv ≫ _ ◁ c ≫ Bimod.TensorBimod.actRight M N = _
  rw [rightUnitor_inv_naturality_assoc,←whisker_exchange_assoc,
    Bimod.TensorBimod.π_tensor_id_actRight]
  change (ρ_ (M.X ⊗ N.X)).inv ≫ (M.X ⊗ N.X) ◁ c ≫
    (α_ M.X N.X C.X).hom ≫ M.X ◁ N.actRight ≫ coequalizer.π _ _ = _
  rw [associator_naturality_right_assoc]
  simp only [rightElementAction,whiskerLeft_comp,Category.assoc]
  monoidal

theorem balanced_element (b : 𝟙_ V ⟶ B.X) :
    ((rightElementAction A B b).app M ▷ N.X) ≫
        coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft) =
      (M.X ◁ (leftElementAction B C b).app N) ≫ coequalizer.π _ _ := by
  change (((ρ_ M.X).inv ≫ M.X ◁ b ≫ M.actRight) ▷ N.X) ≫ coequalizer.π _ _ = _
  simp only [comp_whiskerRight,Category.assoc]
  rw [coequalizer.condition]
  simp only [comp_whiskerRight,whiskerLeft_comp,Category.assoc,leftElementAction]
  rw [associator_naturality_middle_assoc]
  monoidal

end
end MaoLuCentralBimod
