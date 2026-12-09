import MaoLuBimoduleBidual.Support.EnrichedEndMap
import MaoLuBimoduleBidual.Support.ModuleDGHomComplexNaturality
import MaoLuBimoduleBidual.Support.BimoduleHomBifunctor

/-! Intertwiners of endomorphism representations are genuine bimodule maps. -/

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B C : Algebra R}

theorem moduleTensorUncurry_target {M N N' : LeftModule A} {T : Complex.{u,u} R}
    (g : T ⟶ moduleHomComplex M N) (f : N ⟶ N') :
    moduleTensorUncurry (g ≫ moduleHomPostcomp M f) = moduleTensorUncurry g ≫ f := by
  simpa only [moduleTensorHomAdjunction_homEquiv_symm] using
    (moduleTensorHomAdjunction M).homEquiv_naturality_right_symm g f

theorem moduleEndAction_intertwines_iff {M N : LeftModule A}
    (κ : C ⟶ moduleEndAlgebra M) (σ : C ⟶ moduleEndAlgebra N) (f : M ⟶ N) :
    κ.hom ≫ moduleHomPostcomp M f = σ.hom ≫ moduleHomPrecomp f N ↔
      (moduleEndActionRight M κ).hom ≫ f.hom =
        (f.hom ▷ C.X) ≫ (moduleEndActionRight N σ).hom := by
  constructor
  · intro h
    have hh := congrArg (fun t : C.X ⟶ moduleHomComplex M N => moduleTensorUncurry t) h
    dsimp only at hh
    rw [moduleTensorUncurry_target, moduleTensorUncurry_source] at hh
    have hh' := congrArg Mod_.Hom.hom hh
    change (moduleEndActionRight M κ).hom ≫ f.hom =
      (f.hom ⊗ₘ 𝟙 C.X) ≫ (moduleEndActionRight N σ).hom at hh'
    simpa only [tensorHom_id] using hh'
  · intro h
    apply (moduleTensorHomEquiv M C.X N).symm.injective
    change moduleTensorUncurry (κ.hom ≫ moduleHomPostcomp M f) =
      moduleTensorUncurry (σ.hom ≫ moduleHomPrecomp f N)
    rw [moduleTensorUncurry_target, moduleTensorUncurry_source]
    apply Mod_.hom_ext
    change (moduleEndActionRight M κ).hom ≫ f.hom =
      (f.hom ⊗ₘ 𝟙 C.X) ≫ (moduleEndActionRight N σ).hom
    simpa only [tensorHom_id] using h

def moduleEndActionMap {M N : LeftModule A}
    {κ : C ⟶ moduleEndAlgebra M} {σ : C ⟶ moduleEndAlgebra N} (f : M ⟶ N)
    (h : κ.hom ≫ moduleHomPostcomp M f = σ.hom ≫ moduleHomPrecomp f N) :
    moduleEndActionBimodule M κ ⟶ moduleEndActionBimodule N σ where
  hom := f.hom
  left_act_hom := IsMod_Hom.smul_hom (A := A.X) (f := f.hom)
  right_act_hom := (moduleEndAction_intertwines_iff κ σ f).1 h

theorem bimoduleRightActionCurry_naturality {P Q : Bimod A C} (f : P ⟶ Q) :
    (bimoduleRightActionEndHom P).hom ≫ moduleHomPostcomp (InternalBimodule.toLeftModule P) (bimoduleLeftMap f) =
      (bimoduleRightActionEndHom Q).hom ≫ moduleHomPrecomp (bimoduleLeftMap f) (InternalBimodule.toLeftModule Q) := by
  apply (moduleEndAction_intertwines_iff _ _ _).2
  change (moduleTensorUncurry (moduleTensorCurry (InternalBimodule.rightActionHom P))).hom ≫ f.hom =
    (f.hom ▷ C.X) ≫ (moduleTensorUncurry (moduleTensorCurry (InternalBimodule.rightActionHom Q))).hom
  rw [moduleTensorUncurry_curry, moduleTensorUncurry_curry]
  exact f.right_act_hom

namespace ModuleDGFunctorToModule
variable (F : ModuleDGFunctorToModule A B)

def bimoduleMap {P Q : Bimod A C} (f : P ⟶ Q) : F.bimoduleObj P ⟶ F.bimoduleObj Q :=
  moduleEndActionMap (F.toFunctor.map (bimoduleLeftMap f)) (by
    change ((bimoduleRightActionEndHom P).hom ≫ F.homComplexMap _ _) ≫
        moduleHomPostcomp _ (F.toFunctor.map (bimoduleLeftMap f)) =
      ((bimoduleRightActionEndHom Q).hom ≫ F.homComplexMap _ _) ≫
        moduleHomPrecomp (F.toFunctor.map (bimoduleLeftMap f)) _
    rw [Category.assoc, ← F.homComplexMap_postcomp, ← Category.assoc,
      bimoduleRightActionCurry_naturality, Category.assoc, F.homComplexMap_precomp, Category.assoc])

def bimoduleFunctor (C : Algebra R) : Bimod A C ⥤ Bimod B C where
  obj := F.bimoduleObj
  map := F.bimoduleMap
  map_id P := by
    apply Bimod.hom_ext
    have h : bimoduleLeftMap (𝟙 P) = 𝟙 (InternalBimodule.toLeftModule P) := by
      apply Mod_.hom_ext
      rfl
    change (F.toFunctor.map (bimoduleLeftMap (𝟙 P))).hom = 𝟙 _
    rw [h, F.toFunctor.map_id]
    rfl
  map_comp f g := by
    apply Bimod.hom_ext
    have h : bimoduleLeftMap (f ≫ g) = bimoduleLeftMap f ≫ bimoduleLeftMap g := by
      apply Mod_.hom_ext
      rfl
    change (F.toFunctor.map (bimoduleLeftMap (f ≫ g))).hom =
      (F.toFunctor.map (bimoduleLeftMap f)).hom ≫ (F.toFunctor.map (bimoduleLeftMap g)).hom
    rw [h, F.toFunctor.map_comp]
    rfl

end ModuleDGFunctorToModule
end DGAlgebra
