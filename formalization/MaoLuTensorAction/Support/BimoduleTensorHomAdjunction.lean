import MaoLuTensorAction.Support.BimoduleHomLinearity
import MaoLuTensorAction.Support.BimoduleTensorModule

universe u
set_option maxHeartbeats 500000
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleTensorHomEquiv (P : Bimod A B) (N : LeftModule B) (M : LeftModule A) :
    ((bimoduleTensorModuleFunctor P).obj N ⟶ M) ≃ (N ⟶ (bimoduleHomModuleFunctor P).obj M) where
  toFun f := Mod_.Hom.mk' (moduleTensorCurry (bimoduleTensorProjection P N ≫ f)) (by
    let g : N.X ⟶ ((bimoduleHomModuleFunctor P).obj M).X :=
      moduleTensorCurry (bimoduleTensorProjection P N ≫ f)
    have hm := (bimoduleHomModule_linear_iff_balanced P M N g).2 (by
      dsimp only [g]
      rw [moduleTensorUncurry_curry]
      simpa only [Category.assoc] using
        congrArg (fun k => k ≫ f.hom) (bimoduleTensor_balanced P N))
    exact hm.smul_hom)
  invFun g := bimoduleTensorDesc P N (moduleTensorUncurry g.hom)
    ((bimoduleHomModule_linear_iff_balanced P M N g.hom).1 inferInstance)
  left_inv f := by
    apply Mod_.hom_ext
    apply coequalizer.hom_ext
    change bimoduleTensorπ P N ≫
      (bimoduleTensorDesc P N (moduleTensorUncurry (moduleTensorCurry (bimoduleTensorProjection P N ≫ f))) _).hom =
        bimoduleTensorπ P N ≫ f.hom
    rw [bimoduleTensorπ_desc, moduleTensorUncurry_curry]
    rfl
  right_inv g := by
    apply Mod_.hom_ext
    apply (moduleTensorHomEquiv (InternalBimodule.toLeftModule P) N.X M).symm.injective
    change moduleTensorUncurry (moduleTensorCurry (bimoduleTensorProjection P N ≫
      bimoduleTensorDesc P N (moduleTensorUncurry g.hom) _)) = moduleTensorUncurry g.hom
    rw [moduleTensorUncurry_curry]
    apply Mod_.hom_ext
    change bimoduleTensorπ P N ≫ (bimoduleTensorDesc P N (moduleTensorUncurry g.hom) _).hom =
      (moduleTensorUncurry g.hom).hom
    rw [bimoduleTensorπ_desc]

@[reassoc]
theorem bimoduleTensorHomEquiv_symm_π (P : Bimod A B) (N : LeftModule B) (M : LeftModule A)
    (g : N ⟶ (bimoduleHomModuleFunctor P).obj M) :
    bimoduleTensorπ P N ≫ ((bimoduleTensorHomEquiv P N M).symm g).hom =
      (moduleTensorUncurry g.hom).hom :=
  bimoduleTensorπ_desc P N (moduleTensorUncurry g.hom)
    ((bimoduleHomModule_linear_iff_balanced P M N g.hom).1 inferInstance)

def bimoduleTensorHomAdjunction (P : Bimod A B) :
    bimoduleTensorModuleFunctor P ⊣ bimoduleHomModuleFunctor P :=
  Adjunction.mkOfHomEquiv {
    homEquiv := bimoduleTensorHomEquiv P
    homEquiv_naturality_left_symm := by
      intro N' N M f g
      apply Mod_.hom_ext
      apply coequalizer.hom_ext
      change bimoduleTensorπ P N' ≫
          ((bimoduleTensorHomEquiv P N' M).symm (f ≫ g)).hom =
        bimoduleTensorπ P N' ≫ (((bimoduleTensorModuleFunctor P).map f).hom ≫
          ((bimoduleTensorHomEquiv P N M).symm g).hom)
      rw [bimoduleTensorHomEquiv_symm_π, ← Category.assoc, bimoduleTensorπ_map, Category.assoc,
        bimoduleTensorHomEquiv_symm_π]
      change (moduleTensorUncurry (f.hom ≫ g.hom)).hom =
        (P.X ◁ f.hom) ≫ (moduleTensorUncurry g.hom).hom
      rw [moduleTensorUncurry_precomp]
      change (𝟙 P.X ⊗ₘ f.hom) ≫ (moduleTensorUncurry g.hom).hom =
        (P.X ◁ f.hom) ≫ (moduleTensorUncurry g.hom).hom
      rw [id_tensorHom]
    homEquiv_naturality_right := by
      intro N M M' f g
      apply Mod_.hom_ext
      change moduleTensorCurry (bimoduleTensorProjection P N ≫ (f ≫ g)) =
        moduleTensorCurry (bimoduleTensorProjection P N ≫ f) ≫ ((bimoduleHomModuleFunctor P).map g).hom
      rw [bimoduleHomModuleFunctor_map_hom, ← Category.assoc, moduleTensorCurry_postcomp] }

end DGAlgebra
