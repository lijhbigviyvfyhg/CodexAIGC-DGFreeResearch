import MaoLuScalar.Restriction

namespace MaoLuScalar
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra Limits
open scoped Mon_Class Mod_Class
set_option maxHeartbeats 10000
noncomputable section
universe u v
section Monoidal
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasCoequalizers V]
  [∀ X : V, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {A B C D : Mon_ V}

def restrictionTensorIso (f : A ⟶ B) (M : Bimod B C) (N : Bimod C D) :
    (Restriction.restrictLeftObj f M).tensorBimod N ≅
      Restriction.restrictLeftObj f (M.tensorBimod N) :=
  Bimod.isoOfIso (Iso.refl _) (by
    simp only [Iso.refl_hom,Category.comp_id,whiskerLeft_id,Category.id_comp]
    haveI : Epi ((tensorLeft A.X).map (coequalizer.π (M.actRight ▷ N.X)
      ((α_ M.X C.X N.X).hom ≫ M.X ◁ N.actLeft))) :=
      Cofork.IsColimit.epi (isColimitOfHasCoequalizerOfPreservesColimit (tensorLeft A.X)
        (M.actRight ▷ N.X) ((α_ M.X C.X N.X).hom ≫ M.X ◁ N.actLeft))
    apply (cancel_epi ((tensorLeft A.X).map (coequalizer.π (M.actRight ▷ N.X)
      ((α_ M.X C.X N.X).hom ≫ M.X ◁ N.actLeft)))).1
    change (A.X ◁ coequalizer.π (M.actRight ▷ N.X) ((α_ M.X C.X N.X).hom ≫ M.X ◁ N.actLeft)) ≫
        Bimod.TensorBimod.actLeft (Restriction.restrictLeftObj f M) N=
      (A.X ◁ coequalizer.π (M.actRight ▷ N.X) ((α_ M.X C.X N.X).hom ≫ M.X ◁ N.actLeft)) ≫
        (f.hom ▷ (M.tensorBimod N).X ≫ Bimod.TensorBimod.actLeft M N)
    erw [Bimod.TensorBimod.whiskerLeft_π_actLeft (Restriction.restrictLeftObj f M) N]
    erw [whisker_exchange_assoc,Bimod.TensorBimod.whiskerLeft_π_actLeft M N]
    change (α_ A.X M.X N.X).inv ≫ ((f.hom ▷ M.X ≫ M.actLeft) ▷ N.X) ≫ coequalizer.π _ _=_
    rw [comp_whiskerRight]
    simp only [Category.assoc]
    erw [← associator_inv_naturality_left_assoc]
    rfl) (by
      change Bimod.TensorBimod.actRight M N ≫ 𝟙 _=
        (𝟙 _ ▷ D.X) ≫ Bimod.TensorBimod.actRight M N
      simp only [Category.comp_id,id_whiskerRight,Category.id_comp])

def scalarRegularMap (f : A ⟶ B) : Bimod.regular A ⟶
    Restriction.restrictLeftObj f (Restriction.restrictRightObj f (Bimod.regular B)) where
  hom := f.hom
  left_act_hom := by
    change μ[A.X] ≫ f.hom=(A.X ◁ f.hom) ≫ f.hom ▷ B.X ≫ μ[B.X]
    rw [← Category.assoc,← MonoidalCategory.tensorHom_def']
    exact IsMon_Hom.mul_hom f.hom
  right_act_hom := by
    change μ[A.X] ≫ f.hom=(f.hom ▷ A.X) ≫ B.X ◁ f.hom ≫ μ[B.X]
    rw [← Category.assoc,← MonoidalCategory.tensorHom_def]
    exact IsMon_Hom.mul_hom f.hom

def scalarUnitBimodGeneric (f : A ⟶ B) (N : Bimod A D) :
    N ⟶ Restriction.restrictLeftObj f
      ((Restriction.restrictRightObj f (Bimod.regular B)).tensorBimod N) :=
  (Bimod.leftUnitorBimod N).inv ≫ Bimod.whiskerRight (scalarRegularMap f) N ≫
    (restrictionTensorIso f (Restriction.restrictRightObj f (Bimod.regular B)) N).hom

theorem scalarUnitBimodGeneric_hom (f : A ⟶ B) (N : Bimod A D) :
    (scalarUnitBimodGeneric f N).hom=(λ_ N.X).inv ≫ (η[B.X] ▷ N.X) ≫
      coequalizer.π (((Restriction.restrictRightObj f (Bimod.regular B)).actRight) ▷ N.X)
        ((α_ B.X A.X N.X).hom ≫ B.X ◁ N.actLeft) := by
  change ((λ_ N.X).inv ≫ (η[A.X] ▷ N.X) ≫ coequalizer.π _ _) ≫
      ((Bimod.whiskerRight (scalarRegularMap f) N).hom ≫ 𝟙 _)=_
  rw [Category.comp_id,Category.assoc,Category.assoc]
  change (λ_ N.X).inv ≫ (η[A.X] ▷ N.X) ≫ (coequalizer.π _ _ ≫
      balancedTensorWhiskerRight (scalarRegularMap f) N)=_
  rw [balancedTensorWhiskerRight_π]
  change (λ_ N.X).inv ≫ (η[A.X] ▷ N.X) ≫ f.hom ▷ N.X ≫ coequalizer.π _ _=_
  rw [← comp_whiskerRight_assoc,IsMon_Hom.one_hom f.hom]
  rfl

end Monoidal
end
end MaoLuScalar
