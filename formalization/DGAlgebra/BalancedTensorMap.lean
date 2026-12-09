import Mathlib.CategoryTheory.Monoidal.Bimod

open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {C : Type*} [Category C] [MonoidalCategory C] [HasCoequalizers C]
  {X A Y : Mon_ C}

def balancedTensorWhiskerLeft (P : Bimod X A) {Q Q' : Bimod A Y} (g : Q ⟶ Q') :
    Bimod.TensorBimod.X P Q ⟶ Bimod.TensorBimod.X P Q' :=
  colimMap
    (parallelPairHom _ _ _ _ (_ ◁ g.hom) (_ ◁ g.hom)
      (by rw [whisker_exchange])
      (by
        simp only [Category.assoc, tensor_whiskerLeft, Iso.inv_hom_id_assoc,
          Iso.cancel_iso_hom_left]
        slice_lhs 1 2 => rw [← whiskerLeft_comp, Bimod.Hom.left_act_hom]
        simp))

def balancedTensorWhiskerRight {P P' : Bimod X A} (f : P ⟶ P') (Q : Bimod A Y) :
    Bimod.TensorBimod.X P Q ⟶ Bimod.TensorBimod.X P' Q :=
  colimMap
    (parallelPairHom _ _ _ _ (f.hom ▷ _ ▷ _) (f.hom ▷ _)
      (by rw [← comp_whiskerRight, Bimod.Hom.right_act_hom, comp_whiskerRight])
      (by
        slice_lhs 2 3 => rw [whisker_exchange]
        simp))

@[reassoc]
theorem balancedTensorWhiskerLeft_π (P : Bimod X A) {Q Q' : Bimod A Y} (g : Q ⟶ Q') :
    coequalizer.π _ _ ≫ balancedTensorWhiskerLeft P g =
      (P.X ◁ g.hom) ≫ coequalizer.π (P.actRight ▷ Q'.X)
        ((α_ P.X A.X Q'.X).hom ≫ P.X ◁ Q'.actLeft) := by
  change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ = _
  rw [ι_colimMap, parallelPairHom_app_one]

@[reassoc]
theorem balancedTensorWhiskerRight_π {P P' : Bimod X A} (f : P ⟶ P') (Q : Bimod A Y) :
    coequalizer.π _ _ ≫ balancedTensorWhiskerRight f Q =
      (f.hom ▷ Q.X) ≫ coequalizer.π (P'.actRight ▷ Q.X)
        ((α_ P'.X A.X Q.X).hom ≫ P'.X ◁ Q.actLeft) := by
  change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ = _
  rw [ι_colimMap, parallelPairHom_app_one]

end DGAlgebra
