import MaoLuKoszulEvaluation.Support.BimoduleTensorHomUnitRightLinear
import MaoLuKoszulEvaluation.Support.BimoduleTensorHomCounitRightLinear

/-! The actual balanced tensor and actual Hom with both outer actions are adjoint on strict bimodules. -/

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {B A C : Algebra R}

theorem bimoduleLeftMap_comp {P Q S : Bimod B A} (f : P ⟶ Q) (g : Q ⟶ S) :
    bimoduleLeftMap (f ≫ g) = bimoduleLeftMap f ≫ bimoduleLeftMap g := by
  apply Mod_.hom_ext
  rfl

theorem bimoduleLeftMap_id (P : Bimod B A) :
    bimoduleLeftMap (𝟙 P) = 𝟙 (InternalBimodule.toLeftModule P) := by
  apply Mod_.hom_ext
  rfl

theorem bimoduleLeftMap_injective {P Q : Bimod B A} {f g : P ⟶ Q}
    (h : bimoduleLeftMap f = bimoduleLeftMap g) : f = g :=
  Bimod.hom_ext _ _ (congrArg Mod_.Hom.hom h)

theorem nativeBimoduleTensorLeft_leftMap (P : Bimod B A) {N N' : Bimod A C} (f : N ⟶ N') :
    bimoduleLeftMap (Bimod.whiskerLeft P f) =
      (bimoduleTensorModuleFunctor P).map (bimoduleLeftMap f) := by
  apply Mod_.hom_ext
  rfl

theorem nativeBimoduleHom_leftMap (P : Bimod B A) {M M' : Bimod B C} (f : M ⟶ M') :
    bimoduleLeftMap ((bimoduleHomDGFunctor P).bimoduleMap f) =
      (bimoduleHomModuleFunctor P).map (bimoduleLeftMap f) := by
  apply Mod_.hom_ext
  rfl

def nativeBimoduleTensorHomUnitApp (P : Bimod B A) (N : Bimod A C) :
    N ⟶ (bimoduleHomDGFunctor P).bimoduleObj (P.tensorBimod N) where
  hom := ((bimoduleTensorHomAdjunction P).unit.app (InternalBimodule.toLeftModule N)).hom
  left_act_hom := IsMod_Hom.smul_hom (A := A.X)
    (f := ((bimoduleTensorHomAdjunction P).unit.app (InternalBimodule.toLeftModule N)).hom)
  right_act_hom := bimoduleTensorHomUnit_rightLinear P N

def nativeBimoduleTensorHomCounitApp (P : Bimod B A) (M : Bimod B C) :
    P.tensorBimod ((bimoduleHomDGFunctor P).bimoduleObj M) ⟶ M where
  hom := ((bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule M)).hom
  left_act_hom := IsMod_Hom.smul_hom (A := B.X)
    (f := ((bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule M)).hom)
  right_act_hom := bimoduleTensorHomCounit_rightLinear P M

theorem nativeBimoduleTensorHomUnitApp_leftMap (P : Bimod B A) (N : Bimod A C) :
    bimoduleLeftMap (nativeBimoduleTensorHomUnitApp P N) =
      (bimoduleTensorHomAdjunction P).unit.app (InternalBimodule.toLeftModule N) := by
  apply Mod_.hom_ext
  rfl

theorem nativeBimoduleTensorHomCounitApp_leftMap (P : Bimod B A) (M : Bimod B C) :
    bimoduleLeftMap (nativeBimoduleTensorHomCounitApp P M) =
      (bimoduleTensorHomAdjunction P).counit.app (InternalBimodule.toLeftModule M) := by
  apply Mod_.hom_ext
  rfl

def nativeBimoduleTensorHomUnit (P : Bimod B A) (C : Algebra R) :
    𝟭 (Bimod A C) ⟶ InternalBimodule.tensorLeft P ⋙ (bimoduleHomDGFunctor P).bimoduleFunctor C where
  app := nativeBimoduleTensorHomUnitApp P
  naturality := by
    intro N N' f
    change f ≫ nativeBimoduleTensorHomUnitApp P N' = nativeBimoduleTensorHomUnitApp P N ≫
      (bimoduleHomDGFunctor P).bimoduleMap (Bimod.whiskerLeft P f)
    apply bimoduleLeftMap_injective
    rw [bimoduleLeftMap_comp, bimoduleLeftMap_comp,
      nativeBimoduleTensorHomUnitApp_leftMap, nativeBimoduleTensorHomUnitApp_leftMap,
      nativeBimoduleHom_leftMap, nativeBimoduleTensorLeft_leftMap]
    exact (bimoduleTensorHomAdjunction P).unit.naturality (bimoduleLeftMap f)

end DGAlgebra
