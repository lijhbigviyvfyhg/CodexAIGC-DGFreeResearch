import MaoLuTiltingAction.BaseModuleModel

namespace MaoLuTiltingAction
open CategoryTheory MonoidalCategory DGAlgebra MaoLuBimod
open scoped Mon_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]

def baseMap (A : DGAlgebra.Algebra R) : baseAlgebra R⟶A := default

theorem baseMap_hom (A : DGAlgebra.Algebra R) : (baseMap A).hom=η[A.X] := rfl

def restrictionToBaseIso (A B : DGAlgebra.Algebra R) (M : Bimod A B) :
    InternalBimodule.restrictRightObj (baseMap B) M ≅
      (baseBimoduleEquivalence A).functor.obj ((forgetRightAction A B).obj M) := by
  refine Bimod.isoOfIso (Iso.refl M.X) ?_ ?_
  · change M.actLeft ≫ 𝟙 _=(A.X ◁ 𝟙 M.X) ≫ M.actLeft
    simp only [whiskerLeft_id,Category.comp_id,Category.id_comp]
  · change (InternalBimodule.restrictRightObj (baseMap B) M).actRight ≫ 𝟙 M.X=
      (𝟙 M.X) ▷ (baseAlgebra R).X ≫ (InternalModule.toBimodObj A ((forgetRightAction A B).obj M)).actRight
    simp only [MonoidalCategory.id_whiskerRight,Category.comp_id,Category.id_comp]
    rw [InternalModule.unitRightAction,InternalModule.unitRightAction]
    exact Category.comp_id _

def restrictionToBaseNatIso (A B : DGAlgebra.Algebra R) :
    InternalBimodule.restrictRight (D := A) (baseMap B) ≅
      forgetRightAction A B ⋙ (baseBimoduleEquivalence A).functor :=
  NatIso.ofComponents (restrictionToBaseIso A B) (by
    intro M N f
    apply Bimod.hom_ext
    change f.hom ≫ 𝟙 N.X=𝟙 M.X ≫ f.hom
    simp only [Category.comp_id,Category.id_comp])

def baseGraph (A : DGAlgebra.Algebra R) : Bimod A (baseAlgebra R) := MaoLuQuasiIsoPicard.graph (baseMap A)

def baseGraphModuleIso (A : DGAlgebra.Algebra R) :
    (forgetRightAction A (baseAlgebra R)).obj (baseGraph A) ≅ regularModule A := Iso.refl _

def strictTensorBaseGraphIso (A : DGAlgebra.Algebra R) (M : Bimod A A) :
    M.tensorBimod (baseGraph A) ≅ (baseBimoduleEquivalence A).functor.obj ((forgetRightAction A A).obj M) :=
  MaoLuDPicTwists.rightRestrictionTensorIso (baseMap A) M (Bimod.regular A) ≪≫
    (InternalBimodule.restrictRight (D := A) (baseMap A)).mapIso (Bimod.rightUnitorBimod M) ≪≫
      restrictionToBaseIso A A M

end
end MaoLuTiltingAction
