import MaoLuTensorAction.Support.BimoduleTensorBifunctor
import MaoLuTensorAction.Support.BimoduleHomComplex
import Mathlib.CategoryTheory.Adjunction.Mates

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleLeftMap {P Q : Bimod B A} (f : P ⟶ Q) :
    InternalBimodule.toLeftModule P ⟶ InternalBimodule.toLeftModule Q :=
  Mod_.Hom.mk' f.hom f.left_act_hom

def bimoduleHomModuleNatTrans {P Q : Bimod B A} (f : P ⟶ Q) :
    bimoduleHomModuleFunctor Q ⟶ bimoduleHomModuleFunctor P :=
  conjugateEquiv (bimoduleTensorHomAdjunction Q) (bimoduleTensorHomAdjunction P)
    (bimoduleTensorModuleNatTrans f)

@[reassoc]
theorem bimoduleTensorHomAdjunction_counit_π (P : Bimod B A) (N : LeftModule B) :
    bimoduleTensorπ P ((bimoduleHomModuleFunctor P).obj N) ≫
        ((bimoduleTensorHomAdjunction P).counit.app N).hom =
      (moduleHomEvaluation (InternalBimodule.toLeftModule P) N).hom := by
  change bimoduleTensorπ P ((bimoduleHomModuleFunctor P).obj N) ≫
    ((bimoduleTensorHomEquiv P ((bimoduleHomModuleFunctor P).obj N) N).symm (𝟙 _)).hom = _
  rw [bimoduleTensorHomEquiv_symm_π]
  rfl

theorem bimoduleHomModuleNatTrans_hom {P Q : Bimod B A} (f : P ⟶ Q) (N : LeftModule B) :
    ((bimoduleHomModuleNatTrans f).app N).hom = moduleHomPrecomp (bimoduleLeftMap f) N := by
  let β := bimoduleHomModuleNatTrans f
  have h := congrArg
    (fun k : (bimoduleTensorModuleFunctor P).obj ((bimoduleHomModuleFunctor Q).obj N) ⟶ N =>
      bimoduleTensorπ P ((bimoduleHomModuleFunctor Q).obj N) ≫ k.hom)
    (conjugateEquiv_counit (bimoduleTensorHomAdjunction Q) (bimoduleTensorHomAdjunction P)
      (bimoduleTensorModuleNatTrans f) N)
  change bimoduleTensorπ P ((bimoduleHomModuleFunctor Q).obj N) ≫
      (((bimoduleTensorModuleFunctor P).map (β.app N)).hom ≫
        ((bimoduleTensorHomAdjunction P).counit.app N).hom) =
    bimoduleTensorπ P ((bimoduleHomModuleFunctor Q).obj N) ≫
      ((bimoduleTensorMap f ((bimoduleHomModuleFunctor Q).obj N)).hom ≫
        ((bimoduleTensorHomAdjunction Q).counit.app N).hom) at h
  rw [bimoduleTensorπ_map_assoc, bimoduleTensorHomAdjunction_counit_π,
    bimoduleTensorπ_bimoduleTensorMap_assoc, bimoduleTensorHomAdjunction_counit_π] at h
  apply (moduleTensorHomEquiv (InternalBimodule.toLeftModule P)
    (moduleHomComplex (InternalBimodule.toLeftModule Q) N) N).symm.injective
  change moduleTensorUncurry (β.app N).hom = moduleTensorUncurry (moduleHomPrecomp (bimoduleLeftMap f) N)
  rw [moduleTensorUncurry_eq_evaluation, moduleTensorUncurry_eq_evaluation]
  apply Mod_.hom_ext
  change (P.X ◁ (β.app N).hom) ≫ (moduleHomEvaluation (InternalBimodule.toLeftModule P) N).hom =
    (P.X ◁ moduleHomPrecomp (bimoduleLeftMap f) N) ≫
      (moduleHomEvaluation (InternalBimodule.toLeftModule P) N).hom
  have hn := congrArg Mod_.Hom.hom (moduleHomEvaluation_precomp (bimoduleLeftMap f) N)
  change (𝟙 P.X ⊗ₘ moduleHomPrecomp (bimoduleLeftMap f) N) ≫
      (moduleHomEvaluation (InternalBimodule.toLeftModule P) N).hom =
    (f.hom ⊗ₘ 𝟙 (moduleHomComplex (InternalBimodule.toLeftModule Q) N)) ≫
      (moduleHomEvaluation (InternalBimodule.toLeftModule Q) N).hom at hn
  rw [id_tensorHom, tensorHom_id] at hn
  exact h.trans hn.symm

def bimoduleHomModuleBifunctor (B A : Algebra R) :
    (Bimod B A)ᵒᵖ ⥤ LeftModule B ⥤ LeftModule A where
  obj P := bimoduleHomModuleFunctor P.unop
  map f := bimoduleHomModuleNatTrans f.unop
  map_id P := by
    dsimp only [unop_id, bimoduleHomModuleNatTrans]
    have hi : bimoduleTensorModuleNatTrans (𝟙 P.unop) = 𝟙 _ :=
      (bimoduleTensorModuleBifunctor B A).map_id P.unop
    rw [hi]
    exact conjugateEquiv_id (bimoduleTensorHomAdjunction P.unop)
  map_comp {P Q S} f g := by
    dsimp only [unop_comp, bimoduleHomModuleNatTrans]
    have hc : bimoduleTensorModuleNatTrans (g.unop ≫ f.unop) =
        bimoduleTensorModuleNatTrans g.unop ≫ bimoduleTensorModuleNatTrans f.unop :=
      (bimoduleTensorModuleBifunctor B A).map_comp g.unop f.unop
    rw [hc]
    exact (conjugateEquiv_comp (bimoduleTensorHomAdjunction P.unop) (bimoduleTensorHomAdjunction Q.unop)
      (bimoduleTensorHomAdjunction S.unop) (bimoduleTensorModuleNatTrans f.unop)
      (bimoduleTensorModuleNatTrans g.unop)).symm

end DGAlgebra
