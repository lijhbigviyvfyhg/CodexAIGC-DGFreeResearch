import MaoLuExact.ZeroScalar

namespace MaoLuExact
open CategoryTheory MonoidalCategory HomologicalComplex MaoLuBimod MaoLuDual DGAlgebra
noncomputable section
variable {R : Type} [CommRing R]

def paperAugmentation0 (D : MaoLuDG.DGData R) : (MaoLuExt.dgAlgebra D).X.X 0 ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom ((MaoLuResolution.augmentation R).toLinearMap.comp (MaoLuExt.zAlgPiece R 0).subtype)

def paperAugmentation (D : MaoLuDG.DGData R) : (MaoLuExt.dgAlgebra D).X ⟶ (baseAlgebra R).X :=
  mkHomToSingle (paperAugmentation0 D) (by
    intro i hi
    change i+1=0 at hi
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change paperAugmentation0 D ((MaoLuExt.dgAlgebra D).X.d i 0 x)=0
    rw [paper_nonnegative R D i (by omega) x,map_zero,map_zero])

theorem paperAugmentation_f0 (D : MaoLuDG.DGData R) :
    (paperAugmentation D).f 0=paperAugmentation0 D ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv := mkHomToSingle_f _ _

theorem paperAugmentation0_unit (D : MaoLuDG.DGData R) :
    algebraUnitComponent (MaoLuExt.dgAlgebra D) ≫ paperAugmentation0 D=𝟙 (ModuleCat.of R R) := by
  rw [MaoLuExt.dg_algebraUnitComponent]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change MaoLuResolution.augmentation R (algebraMap R (MaoLuResolution.A R) r)=r
  simp

theorem paper_unit_augmentation (D : MaoLuDG.DGData R) :
    (unitMorphism (MaoLuExt.dgAlgebra D)).hom ≫ paperAugmentation D=𝟙 (baseAlgebra R).X := by
  apply from_single_hom_ext
  simp only [HomologicalComplex.comp_f,HomologicalComplex.id_f]
  apply (cancel_epi (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv).1
  trans (singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R))).inv
  · rw [← Category.assoc]
    change algebraUnitComponent (MaoLuExt.dgAlgebra D) ≫ (paperAugmentation D).f 0=_
    rw [paperAugmentation_f0,← Category.assoc,paperAugmentation0_unit]
    exact Category.id_comp _
  · exact (Category.comp_id _).symm

theorem paperAugmentation_f_ne (D : MaoLuDG.DGData R) (q : ℤ) (hq : q≠0) :
    (paperAugmentation D).f q=0 :=
  (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat R)) q hq).eq_of_tgt _ _

end
end MaoLuExact
