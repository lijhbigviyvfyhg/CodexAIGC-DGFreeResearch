import MaoLuCentralBimod.ScalarActions

namespace MaoLuCentralBimod
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuDerivedTensor
open scoped Mon_Class
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def rightFold : opposite (constantAlgebra (R := R) S) ⟶ constantAlgebra (R := R) S :=
  envelopingRightMap _ _ ≫ envelopingFold

theorem rightFold_hom : (rightFold (R := R) (S := S)).hom = 𝟙 (constantAlgebra (R := R) S).X :=
  fold_right_hom

theorem constant_commutative :
    (β_ (constantAlgebra (R := R) S).X (constantAlgebra (R := R) S).X).hom ≫
      multiplication (constantAlgebra (R := R) S) = multiplication (constantAlgebra (R := R) S) := by
  have h := IsMon_Hom.mul_hom (rightFold (R := R) (S := S)).hom
  change multiplication (opposite (constantAlgebra (R := R) S)) ≫ rightFold.hom =
    (rightFold.hom ⊗ₘ rightFold.hom) ≫ multiplication (constantAlgebra (R := R) S) at h
  rw [rightFold_hom] at h
  exact (Category.comp_id _).symm.trans (h.trans
    ((congrArg (fun t => t ≫ multiplication (constantAlgebra (R := R) S))
      (MonoidalCategory.id_tensorHom_id (constantAlgebra (R := R) S).X
        (constantAlgebra (R := R) S).X)).trans (Category.id_comp _)))

def centralRegularIso : centralBimodule (regularModule (constantAlgebra (R := R) S)) ≅
    Bimod.regular (constantAlgebra (R := R) S) :=
  Bimod.isoOfIso (Iso.refl _) (by
    simp only [Iso.refl_hom,Category.comp_id,whiskerLeft_id,Category.id_comp,central_left_action]
    rfl) (by
    simp only [Iso.refl_hom,Category.comp_id,id_whiskerRight,Category.id_comp,central_right_action]
    exact constant_commutative)

def centralShiftZeroIso : centralShift (R := R) (S := S) 0 ≅ Bimod.regular (constantAlgebra (R := R) S) :=
  centralFunctor.mapIso (moduleShiftZeroIso (regularModule _)) ≪≫ centralRegularIso

def centralRightIso (M : LeftModule (constantAlgebra (R := R) S)) :
    (rightModuleToOpposite (constantAlgebra (R := R) S)).obj (forgetLeftActionObj (centralBimodule M)) ≅
      (restrictScalars (rightFold (R := R) (S := S))).obj M := by
  let e : ((rightModuleToOpposite (constantAlgebra (R := R) S)).obj
      (forgetLeftActionObj (centralBimodule M))).X ≅
        ((restrictScalars (rightFold (R := R) (S := S))).obj M).X := Iso.refl M.X
  letI : IsMod_Hom (oppositeAlgebra (constantAlgebra (R := R) S)).X e.hom := ⟨by
    change ((β_ (constantAlgebra (R := R) S).X M.X).hom ≫
        (centralBimodule M).actRight) ≫ 𝟙 M.X =
      (constantAlgebra (R := R) S).X ◁ 𝟙 M.X ≫
        (rightFold (R := R) (S := S)).hom ▷ M.X ≫ actionMap M
    rw [central_right_action,rightFold_hom]
    have hb : (β_ (constantAlgebra (R := R) S).X M.X).hom ≫
        (β_ M.X (constantAlgebra (R := R) S).X).hom ≫ actionMap M = actionMap M := by
      change braidMap (constantAlgebra (R := R) S).X M.X ≫
        (braidMap M.X (constantAlgebra (R := R) S).X ≫ actionMap M) = actionMap M
      rw [←Category.assoc,braidMap_involutive,Category.id_comp]
    have hi : 𝟙 (constantAlgebra (R := R) S).X ▷ M.X ≫ actionMap M = actionMap M :=
      (congrArg (fun t => t ≫ actionMap M)
        (MonoidalCategory.id_whiskerRight (constantAlgebra (R := R) S).X M.X)).trans (Category.id_comp _)
    exact (Category.comp_id _).trans (hb.trans
      (hi.symm.trans ((congrArg (fun t => t ≫ (𝟙 (constantAlgebra (R := R) S).X ▷ M.X) ≫ actionMap M)
        (MonoidalCategory.whiskerLeft_id (constantAlgebra (R := R) S).X M.X)).trans
          (Category.id_comp _)).symm))⟩
  exact InternalModule.isoOfUnderlyingIso
    (M := (rightModuleToOpposite (constantAlgebra (R := R) S)).obj (forgetLeftActionObj (centralBimodule M)))
    (N := (restrictScalars rightFold).obj M) e

def rightFoldRegularMap : regularModule (opposite (constantAlgebra (R := R) S)) ⟶
    (restrictScalars (rightFold (R := R) (S := S))).obj (regularModule (constantAlgebra (R := R) S)) :=
  (forgetRightAction _ _).map (MaoLuScalar.scalarRegularMap rightFold)

instance rightFoldRegularMap_isIso : IsIso (rightFoldRegularMap (R := R) (S := S)) := by
  haveI : IsIso ((forgetModule (opposite (constantAlgebra (R := R) S))).map rightFoldRegularMap) := by
    change IsIso (rightFold (R := R) (S := S)).hom
    rw [rightFold_hom]
    exact inferInstanceAs (IsIso (𝟙 ((constantAlgebra (R := R) S).X)))
  exact isIso_of_reflects_iso _ (forgetModule (opposite (constantAlgebra (R := R) S)))

def centralShiftRightIso (n : ℤ) :
    (rightModuleToOpposite (constantAlgebra (R := R) S)).obj
      (forgetLeftActionObj (centralShift (R := R) (S := S) n)) ≅
        shiftModule (regularModule (opposite (constantAlgebra (R := R) S))) n :=
  centralRightIso (shiftedRegular n) ≪≫
    restrictScalarsShiftIso rightFold (regularModule _) n ≪≫
      (moduleShiftFunctor n).mapIso (asIso rightFoldRegularMap).symm

theorem centralShift_kFlat (n : ℤ) : IsBimoduleKFlat (centralShift (R := R) (S := S) n) := by
  constructor
  · exact isKFlat_of_moduleIso (centralLeftIso (shiftedRegular n)).symm
      (isKFlat_shift _ (isKFlat_regularModule _) n)
  · exact isRightKFlat_of_projective_opposite _
      (isKProjective_of_moduleIso (centralShiftRightIso n).symm
        (isKProjective_shiftRegularModule _ n))

end
end MaoLuCentralBimod
