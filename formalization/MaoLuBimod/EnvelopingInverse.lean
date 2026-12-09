import MaoLuBimod.EnvelopingInverseElements
import MaoLuBimod.RightModuleEquivalence

namespace MaoLuBimod
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped Mon_Class Mod_Class
noncomputable section
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 1500000

theorem restriction_right_tmul {A B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (enveloping A B)) (i j q : ℤ) (h : i+j=q)
    (m : M.X.X i) (b : B.X.X j) :
    (leftAsRightAction (rightRestrictionOp M)).f q (tmul M.X B.X i j q h m b)=
      (i*j).negOnePow • leftElem
        (DGAlgebra.InternalModule.toBimodObj (opposite B) (rightRestrictionOp M)) j i q (by omega) b m :=
  leftAsRight_tmul (rightRestrictionOp M) i j q h m b

theorem restriction_middle {A B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (enveloping A B)) :
    DGAlgebra.actionMap (leftRestriction M) ▷ B.X ≫ leftAsRightAction (rightRestrictionOp M)=
      (α_ A.X M.X B.X).hom ≫ A.X ◁ leftAsRightAction (rightRestrictionOp M) ≫
        DGAlgebra.actionMap (leftRestriction M) := by
  apply tensor3_hom_ext
  intro i j k q h a m b
  simp only [leftRestriction_X,rightRestrictionOp_X,HomologicalComplex.comp_f,ModuleCat.comp_apply,
    tmul_whiskerRight,tmul_assoc_hom',tmul_whiskerLeft]
  change (DGAlgebra.actionMap (rightRestrictionOp M)).f q
      ((braidMap M.X B.X).f q (tmul M.X B.X (i+j) k q h
        ((DGAlgebra.actionMap (leftRestriction M)).f (i+j) (tmul A.X M.X i j (i+j) rfl a m)) b))=
    (DGAlgebra.actionMap (leftRestriction M)).f q
      (tmul A.X M.X i (j+k) q (by omega) a
        ((DGAlgebra.actionMap (rightRestrictionOp M)).f (j+k)
          ((braidMap M.X B.X).f (j+k) (tmul M.X B.X j k (j+k) rfl m b))))
  rw [braidMap_tmul,braidMap_tmul,module_map_units,module_map_units]
  change ((i+j)*k).negOnePow •
      leftElem (DGAlgebra.InternalModule.toBimodObj (opposite B) (rightRestrictionOp M))
        k (i+j) q (by omega) b
          (leftElem (DGAlgebra.InternalModule.toBimodObj A (leftRestriction M)) i j (i+j) rfl a m)=
    leftElem (DGAlgebra.InternalModule.toBimodObj A (leftRestriction M)) i (j+k) q (by omega) a
      ((j*k).negOnePow • leftElem
        (DGAlgebra.InternalModule.toBimodObj (opposite B) (rightRestrictionOp M)) k j (j+k) (by omega) b m)
  rw [restricted_commute M k i j (i+j) (j+k) q rfl (by omega) (by omega) b a m,
    leftElem_units_right,smul_smul]
  have hs : ((i+j)*k).negOnePow*(k*i).negOnePow=(j*k).negOnePow := by
    rw [← Int.negOnePow_add,Int.negOnePow_eq_iff]
    exact ⟨i*k,by ring⟩
  rw [hs]

def fromEnvelopingBimod {A B : DGAlgebra.Algebra R}
    (M : DGAlgebra.LeftModule (enveloping A B)) : Bimod A B where
  X := M.X
  actLeft := DGAlgebra.actionMap (leftRestriction M)
  one_actLeft := Mod_Class.one_smul (M:=A.X) (leftRestriction M).X
  left_assoc := Mod_Class.mul_smul (M:=A.X) (leftRestriction M).X
  actRight := leftAsRightAction (rightRestrictionOp M)
  actRight_one := leftAsRight_unit (rightRestrictionOp M)
  right_assoc := leftAsRight_assoc (rightRestrictionOp M)
  middle_assoc := restriction_middle M

def fromEnvelopingFunctor (A B : DGAlgebra.Algebra R) :
    DGAlgebra.LeftModule (enveloping A B) ⥤ Bimod A B where
  obj := fromEnvelopingBimod
  map {M N} f := {
    hom := f.hom
    left_act_hom := by
      exact IsMod_Hom.smul_hom (A:=A.X)
        (f:=((DGAlgebra.restrictScalars (envelopingLeftMap A B)).map f).hom)
    right_act_hom := by
      exact ((leftAsRightFunctor B).map
        ((DGAlgebra.restrictScalars (envelopingRightMap A B)).map f)).right_act_hom }
  map_id _ := Bimod.hom_ext _ _ rfl
  map_comp _ _ := Bimod.hom_ext _ _ rfl

theorem from_to_left {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    (fromEnvelopingBimod (toEnvelopingModule M)).actLeft=M.actLeft := enveloping_recover_left M

theorem from_to_right {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    (fromEnvelopingBimod (toEnvelopingModule M)).actRight=M.actRight := by
  change braidMap M.X B.X ≫ ((envelopingRightMap A B).hom ▷ M.X ≫ envelopingAction M)=_
  rw [enveloping_recover_right]
  change braidMap M.X B.X ≫ (braidMap B.X M.X ≫ M.actRight)=_
  rw [← Category.assoc,braidMap_involutive,Category.id_comp]

def fromToIso {A B : DGAlgebra.Algebra R} (M : Bimod A B) :
    fromEnvelopingBimod (toEnvelopingModule M) ≅ M :=
  Bimod.isoOfIso (Iso.refl M.X)
    (by change (fromEnvelopingBimod (toEnvelopingModule M)).actLeft ≫ 𝟙 M.X=A.X ◁ 𝟙 M.X ≫ M.actLeft
        rw [from_to_left,whiskerLeft_id,Category.id_comp]
        exact Category.comp_id _)
    (by change (fromEnvelopingBimod (toEnvelopingModule M)).actRight ≫ 𝟙 M.X=𝟙 M.X ▷ B.X ≫ M.actRight
        rw [from_to_right,id_whiskerRight,Category.id_comp]
        exact Category.comp_id _)

end
end MaoLuBimod
