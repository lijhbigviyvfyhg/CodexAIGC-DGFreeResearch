import MaoLuScalarSupport.BimoduleTensorFunctor

universe u v
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra.InternalBimodule
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A B D E : Mon_ C}

def restrictLeftTensorIso (u : D ⟶ B) (P : Bimod B A) (Q : Bimod A E) :
    (restrictLeftObj u P).tensorBimod Q ≅ restrictLeftObj u (P.tensorBimod Q) :=
  Bimod.isoOfIso (Iso.refl _) (by
    change Bimod.TensorBimod.actLeft (restrictLeftObj u P) Q ≫ 𝟙 _ =
      (D.X ◁ 𝟙 _) ≫ (u.hom ▷ _ ≫ Bimod.TensorBimod.actLeft P Q)
    simp only [Category.comp_id, whiskerLeft_id, Category.id_comp]
    apply (cancel_epi ((MonoidalCategory.tensorLeft D.X).map (coequalizer.π
      (P.actRight ▷ Q.X) ((α_ P.X A.X Q.X).hom ≫ P.X ◁ Q.actLeft)))).1
    change (D.X ◁ coequalizer.π _ _) ≫ _ = (D.X ◁ coequalizer.π _ _) ≫ (u.hom ▷ _ ≫ _)
    erw [Bimod.TensorBimod.whiskerLeft_π_actLeft (restrictLeftObj u P) Q,
      whisker_exchange_assoc,
      Bimod.TensorBimod.whiskerLeft_π_actLeft P Q]
    change (α_ D.X P.X Q.X).inv ≫ (u.hom ▷ P.X ≫ P.actLeft) ▷ Q.X ≫ coequalizer.π _ _ = _
    simp only [comp_whiskerRight, Category.assoc, associator_inv_naturality_left_assoc]
    rfl) (by
    change Bimod.TensorBimod.actRight (restrictLeftObj u P) Q ≫ 𝟙 _ =
      𝟙 _ ▷ E.X ≫ Bimod.TensorBimod.actRight P Q
    rw [Category.comp_id, id_whiskerRight, Category.id_comp]
    rfl)

@[simp]
theorem restrictLeftTensorIso_hom_hom (u : D ⟶ B) (P : Bimod B A) (Q : Bimod A E) :
    (restrictLeftTensorIso u P Q).hom.hom = 𝟙 (Bimod.TensorBimod.X P Q) := rfl

@[simp]
theorem restrictLeftTensorIso_inv_hom (u : D ⟶ B) (P : Bimod B A) (Q : Bimod A E) :
    (restrictLeftTensorIso u P Q).inv.hom = 𝟙 (Bimod.TensorBimod.X P Q) := rfl

end DGAlgebra.InternalBimodule
