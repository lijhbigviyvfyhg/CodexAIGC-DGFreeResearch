import MaoLuExact.PaperAugmentation
import MaoLuExact.TensorProjection

namespace MaoLuExact
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
variable {R : Type} [CommRing R]

def envelopingProjection (D : MaoLuDG.DGData R) :
    (enveloping (MaoLuExt.dgAlgebra D) (MaoLuExt.dgAlgebra D)).X ⟶ (MaoLuExt.dgAlgebra D).X :=
  (MaoLuExt.dgAlgebra D).X ◁ paperAugmentation D ≫ (ρ_ (MaoLuExt.dgAlgebra D).X).hom

theorem envelopingProjection_left (D : MaoLuDG.DGData R) :
    (envelopingLeftMap (MaoLuExt.dgAlgebra D) (MaoLuExt.dgAlgebra D)).hom ≫ envelopingProjection D=
      𝟙 (MaoLuExt.dgAlgebra D).X := by
  rw [envelopingLeftMap_hom]
  exact tensorProjection_left (unitMorphism (MaoLuExt.dgAlgebra D)).hom
    (paperAugmentation D) (paper_unit_augmentation D)

theorem envelopingProjection_right (D : MaoLuDG.DGData R) :
    (envelopingRightMap (MaoLuExt.dgAlgebra D) (MaoLuExt.dgAlgebra D)).hom ≫ envelopingProjection D=
      paperAugmentation D ≫ (unitMorphism (MaoLuExt.dgAlgebra D)).hom := by
  rw [envelopingRightMap_hom]
  exact tensorProjection_right (unitMorphism (MaoLuExt.dgAlgebra D)).hom (paperAugmentation D)

theorem envelopingProjection_oddDifference (D : MaoLuDG.DGData R) (x : (MaoLuExt.dgAlgebra D).X.X 1) :
    (envelopingProjection D).f 1 (oddDifference (MaoLuExt.dgAlgebra D) x)=x := by
  have hl := congrArg (fun f : (MaoLuExt.dgAlgebra D).X ⟶ (MaoLuExt.dgAlgebra D).X => f.f 1 x)
    (envelopingProjection_left D)
  have hr := congrArg (fun f : (MaoLuExt.dgAlgebra D).X ⟶ (MaoLuExt.dgAlgebra D).X => f.f 1 x)
    (envelopingProjection_right D)
  change (envelopingProjection D).f 1
    ((envelopingLeftMap (MaoLuExt.dgAlgebra D) (MaoLuExt.dgAlgebra D)).hom.f 1 x)=x at hl
  change (envelopingProjection D).f 1
    ((envelopingRightMap (MaoLuExt.dgAlgebra D) (MaoLuExt.dgAlgebra D)).hom.f 1 x)=
      (unitMorphism (MaoLuExt.dgAlgebra D)).hom.f 1 ((paperAugmentation D).f 1 x) at hr
  rw [paperAugmentation_f_ne D 1 (by decide)] at hr
  change (envelopingProjection D).f 1
    ((envelopingRightMap (MaoLuExt.dgAlgebra D) (MaoLuExt.dgAlgebra D)).hom.f 1 x)=
      (unitMorphism (MaoLuExt.dgAlgebra D)).hom.f 1 0 at hr
  rw [map_zero] at hr
  change (envelopingProjection D).f 1
    ((envelopingLeftMap (MaoLuExt.dgAlgebra D) (MaoLuExt.dgAlgebra D)).hom.f 1 x-
      (envelopingRightMap (MaoLuExt.dgAlgebra D) (MaoLuExt.dgAlgebra D)).hom.f 1 x)=x
  rw [map_sub,hl,hr,sub_zero]

end
end MaoLuExact
