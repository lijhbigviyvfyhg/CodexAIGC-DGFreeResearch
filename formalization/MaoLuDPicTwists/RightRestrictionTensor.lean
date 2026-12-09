import MaoLuQuasiIsoPicard

namespace MaoLuDPicTwists
open CategoryTheory MonoidalCategory Limits
noncomputable section
universe u v
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasCoequalizers V]
  [∀ X : V, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {A B C D : Mon_ V}

def rightRestrictionTensorIso (f : C ⟶ D) (M : Bimod A B) (N : Bimod B D) :
    M.tensorBimod (DGAlgebra.InternalBimodule.restrictRightObj f N) ≅
      DGAlgebra.InternalBimodule.restrictRightObj f (M.tensorBimod N) :=
  Bimod.isoOfIso (Iso.refl _) (by
    change Bimod.TensorBimod.actLeft M (DGAlgebra.InternalBimodule.restrictRightObj f N) ≫ 𝟙 _=
      A.X ◁ 𝟙 _ ≫ Bimod.TensorBimod.actLeft M N
    simp only [Category.comp_id,whiskerLeft_id,Category.id_comp]
    rfl) (by
    simp only [Iso.refl_hom,Category.comp_id,id_whiskerRight,Category.id_comp]
    let π := coequalizer.π (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft)
    letI : Epi (π ▷ C.X) := by
      exact Cofork.IsColimit.epi (isColimitOfHasCoequalizerOfPreservesColimit (tensorRight C.X)
        (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft))
    apply (cancel_epi (π ▷ C.X)).1
    change (π ▷ C.X) ≫ Bimod.TensorBimod.actRight M
      (DGAlgebra.InternalBimodule.restrictRightObj f N)=
      (π ▷ C.X) ≫ ((M.tensorBimod N).X ◁ f.hom ≫ Bimod.TensorBimod.actRight M N)
    dsimp only [π]
    erw [Bimod.TensorBimod.π_tensor_id_actRight M
      (DGAlgebra.InternalBimodule.restrictRightObj f N),←whisker_exchange_assoc,
      Bimod.TensorBimod.π_tensor_id_actRight M N]
    rw [associator_naturality_right_assoc]
    change (α_ M.X N.X C.X).hom ≫ M.X ◁ (N.X ◁ f.hom ≫ N.actRight) ≫ π=
      (α_ M.X N.X C.X).hom ≫ M.X ◁ N.X ◁ f.hom ≫ M.X ◁ N.actRight ≫ π
    simp only [whiskerLeft_comp,Category.assoc])

end
end MaoLuDPicTwists
