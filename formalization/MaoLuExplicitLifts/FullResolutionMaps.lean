import MaoLuExplicitLifts.ExtActionIntertwiners
import MaoLuRightActions.ConstantMorphisms

namespace MaoLuExplicitLifts
open MaoLuDG MaoLuExt MaoLuResolution CategoryTheory HomologicalComplex MonoidalCategory DGAlgebra
open MaoLuInvariants MaoLuBimod MaoLuKoszulBimodules MaoLuKoszulDual MaoLuRightActions MaoLuConstantModules
noncomputable section
variable {k : Type} [Field k]

theorem rightRestriction_element {R : Type} [CommRing R] {A B C : DGAlgebra.Algebra R}
    (u : A ⟶ B) (P : Bimod C B) (i j q : ℤ) (h : i+j=q) (v : P.X.X i) (b : A.X.X j) :
    rightElem (InternalBimodule.restrictRightObj u P) i j q h v b =
      rightElem P i j q h v (u.hom.f j b) := by
  change P.actRight.f q ((P.X ◁ u.hom).f q (tmul P.X A.X i j q h v b)) = _
  rw [tmul_whiskerLeft]
  rfl

theorem constantMap_scalarElement {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (s : S) :
    (constantAlgebraMap f).hom.f 0 (scalarElement s) = scalarElement (f s) := by
  apply Subtype.ext
  rfl

def rightSubstitutedResolution1 (a b : k) : Bimod (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3)) :=
  InternalBimodule.restrictRightObj (constantAlgebraMap (subst3 a b)) (koszulBimodule1 k)

def leftSubstitutedResolution1 (a b : k) : Bimod (dgAlgebra (data1 k)) (constantAlgebra (R := k) (Truncated k 3)) :=
  InternalBimodule.restrictLeftObj (originalDGEnd1 a b) (koszulBimodule1 k)

theorem originalResolutionMap1_rightLinear (a b : k) :
    (rightSubstitutedResolution1 a b).actRight ≫ (originalResolutionModuleMap1 a b).hom =
      (originalResolutionModuleMap1 a b).hom ▷ (constantAlgebra (R := k) (Truncated k 3)).X ≫ (leftSubstitutedResolution1 a b).actRight := by
  apply constant_right_hom_of_elements
  intro q s v
  change (originalResolutionModuleMap1 a b).hom.f q
      (rightElem (InternalBimodule.restrictRightObj (constantAlgebraMap (subst3 a b)) (koszulBimodule1 k))
        q 0 q (add_zero q) v s) = rightElem (koszulBimodule1 k) q 0 q (add_zero q) ((originalResolutionModuleMap1 a b).hom.f q v) s
  rw [rightRestriction_element]
  have hs : s = scalarElement s.val := Subtype.ext rfl
  rw [hs, constantMap_scalarElement]
  change (originalResolutionModuleMap1 a b).hom.f q
      (rightElem (resolutionBimodule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) q 0 q (add_zero q) v
        (scalarElement ((subst3 a b) s.val))) =
    rightElem (resolutionBimodule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom) q 0 q (add_zero q)
      ((originalResolutionModuleMap1 a b).hom.f q v) (scalarElement s.val)
  rw [resolutionBimodule_right, resolutionBimodule_right]
  apply Subtype.ext
  exact originalScalarIntertwines1 a b s.val v.val

def originalFullResolutionMap1 (a b : k) :
    rightSubstitutedResolution1 a b ⟶ leftSubstitutedResolution1 a b where
  hom := (originalResolutionModuleMap1 a b).hom
  left_act_hom := IsMod_Hom.smul_hom (A := (dgAlgebra (data1 k)).X) (f := (originalResolutionModuleMap1 a b).hom)
  right_act_hom := originalResolutionMap1_rightLinear a b

def originalFullResolutionIso1 (a : k) (ha : a ≠ 0) (b : k) :
    rightSubstitutedResolution1 a b ≅ leftSubstitutedResolution1 a b := by
  let e := originalResolutionModuleIso1 a ha b
  letI : IsIso (originalFullResolutionMap1 a b).hom := by
    change IsIso (originalResolutionModuleMap1 a b).hom
    rw [← originalResolutionModuleIso1_hom a ha b]
    exact ((forgetModule (dgAlgebra (data1 k))).mapIso e).isIso_hom
  exact Bimod.isoOfIso (asIso (originalFullResolutionMap1 a b).hom)
    (originalFullResolutionMap1 a b).left_act_hom (originalFullResolutionMap1 a b).right_act_hom

theorem originalFullResolutionIso1_hom (a : k) (ha : a ≠ 0) (b : k) :
    (originalFullResolutionIso1 a ha b).hom = originalFullResolutionMap1 a b := by
  apply Bimod.hom_ext
  rfl

def rightSubstitutedResolution2 (a b c : k) : Bimod (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4)) :=
  InternalBimodule.restrictRightObj (constantAlgebraMap (subst4 a b c)) (koszulBimodule2 k)

def leftSubstitutedResolution2 (a b c : k) : Bimod (dgAlgebra (data2 k)) (constantAlgebra (R := k) (Truncated k 4)) :=
  InternalBimodule.restrictLeftObj (originalDGEnd2 a b c) (koszulBimodule2 k)

theorem originalResolutionMap2_rightLinear (a b c : k) :
    (rightSubstitutedResolution2 a b c).actRight ≫ (originalResolutionModuleMap2 a b c).hom =
      (originalResolutionModuleMap2 a b c).hom ▷ (constantAlgebra (R := k) (Truncated k 4)).X ≫ (leftSubstitutedResolution2 a b c).actRight := by
  apply constant_right_hom_of_elements
  intro q s v
  change (originalResolutionModuleMap2 a b c).hom.f q
      (rightElem (InternalBimodule.restrictRightObj (constantAlgebraMap (subst4 a b c)) (koszulBimodule2 k))
        q 0 q (add_zero q) v s) = rightElem (koszulBimodule2 k) q 0 q (add_zero q) ((originalResolutionModuleMap2 a b c).hom.f q v) s
  rw [rightRestriction_element]
  have hs : s = scalarElement s.val := Subtype.ext rfl
  rw [hs, constantMap_scalarElement]
  change (originalResolutionModuleMap2 a b c).hom.f q
      (rightElem (resolutionBimodule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) q 0 q (add_zero q) v
        (scalarElement ((subst4 a b c) s.val))) =
    rightElem (resolutionBimodule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom) q 0 q (add_zero q)
      ((originalResolutionModuleMap2 a b c).hom.f q v) (scalarElement s.val)
  rw [resolutionBimodule_right, resolutionBimodule_right]
  apply Subtype.ext
  exact originalScalarIntertwines2 a b c s.val v.val

def originalFullResolutionMap2 (a b c : k) :
    rightSubstitutedResolution2 a b c ⟶ leftSubstitutedResolution2 a b c where
  hom := (originalResolutionModuleMap2 a b c).hom
  left_act_hom := IsMod_Hom.smul_hom (A := (dgAlgebra (data2 k)).X) (f := (originalResolutionModuleMap2 a b c).hom)
  right_act_hom := originalResolutionMap2_rightLinear a b c

def originalFullResolutionIso2 (a : k) (ha : a ≠ 0) (b c : k) :
    rightSubstitutedResolution2 a b c ≅ leftSubstitutedResolution2 a b c := by
  let e := originalResolutionModuleIso2 a ha b c
  letI : IsIso (originalFullResolutionMap2 a b c).hom := by
    change IsIso (originalResolutionModuleMap2 a b c).hom
    rw [← originalResolutionModuleIso2_hom a ha b c]
    exact ((forgetModule (dgAlgebra (data2 k))).mapIso e).isIso_hom
  exact Bimod.isoOfIso (asIso (originalFullResolutionMap2 a b c).hom)
    (originalFullResolutionMap2 a b c).left_act_hom (originalFullResolutionMap2 a b c).right_act_hom

theorem originalFullResolutionIso2_hom (a : k) (ha : a ≠ 0) (b c : k) :
    (originalFullResolutionIso2 a ha b c).hom = originalFullResolutionMap2 a b c := by
  apply Bimod.hom_ext
  rfl

end
end MaoLuExplicitLifts
