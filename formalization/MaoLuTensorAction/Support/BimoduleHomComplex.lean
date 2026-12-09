import MaoLuTensorAction.Support.BimoduleTensorStrength
import MaoLuScalarSupport.ModuleTensorUncurryNaturality
import MaoLuScalarSupport.AdjunctionTransportCounit

universe u
open CategoryTheory MonoidalCategory HomologicalComplex
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def bimoduleHomComplexAdjunction (p : Bimod B A) (M : LeftModule A) :
    InternalModule.tensorArgumentFunctor ((bimoduleTensorModuleFunctor p).obj M) ⊣
      bimoduleHomModuleFunctor p ⋙ moduleHomCovariant M :=
  ((moduleTensorHomAdjunction M).comp (bimoduleTensorHomAdjunction p)).ofNatIsoLeft
    (bimoduleTensorRightTensorFunctorIso p M).symm

def bimoduleHomComplexFunctorIso (p : Bimod B A) (M : LeftModule A) :
    bimoduleHomModuleFunctor p ⋙ moduleHomCovariant M ≅
      moduleHomCovariant ((bimoduleTensorModuleFunctor p).obj M) :=
  (bimoduleHomComplexAdjunction p M).rightAdjointUniq
    (moduleTensorHomAdjunction ((bimoduleTensorModuleFunctor p).obj M))

def bimoduleHomComplexIso (p : Bimod B A) (M : LeftModule A) (N : LeftModule B) :
    moduleHomComplex M ((bimoduleHomModuleFunctor p).obj N) ≅
      moduleHomComplex ((bimoduleTensorModuleFunctor p).obj M) N :=
  (bimoduleHomComplexFunctorIso p M).app N

@[reassoc]
theorem bimoduleHomComplexIso_postcomp (p : Bimod B A) (M : LeftModule A)
    {N N' : LeftModule B} (f : N ⟶ N') :
    moduleHomPostcomp M ((bimoduleHomModuleFunctor p).map f) ≫ (bimoduleHomComplexIso p M N').hom =
      (bimoduleHomComplexIso p M N).hom ≫
        moduleHomPostcomp ((bimoduleTensorModuleFunctor p).obj M) f :=
  (bimoduleHomComplexFunctorIso p M).hom.naturality f

theorem bimoduleHomComplexAdjunction_counit (p : Bimod B A) (M : LeftModule A) (N : LeftModule B) :
    (bimoduleHomComplexAdjunction p M).counit.app N =
      (bimoduleTensorRightTensorIso p M (moduleHomComplex M ((bimoduleHomModuleFunctor p).obj N))).inv ≫
        (bimoduleTensorModuleFunctor p).map (moduleHomEvaluation M ((bimoduleHomModuleFunctor p).obj N)) ≫
          (bimoduleTensorHomAdjunction p).counit.app N := by
  rw [bimoduleHomComplexAdjunction, adjunctionOfNatIsoLeft_counit, Adjunction.comp_counit_app,
    moduleTensorHomAdjunction_counit]
  simp only [Iso.symm_inv, bimoduleTensorRightTensorFunctorIso, NatIso.ofComponents_hom_app,
    Functor.comp_obj, moduleHomCovariant]
  rfl

theorem bimoduleHomComplexIso_uncurry (p : Bimod B A) (M : LeftModule A) (N : LeftModule B) :
    moduleTensorUncurry (bimoduleHomComplexIso p M N).hom =
      (bimoduleHomComplexAdjunction p M).counit.app N := by
  simpa only [moduleTensorHomAdjunction_homEquiv_symm] using
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (bimoduleHomComplexAdjunction p M)
      (moduleTensorHomAdjunction ((bimoduleTensorModuleFunctor p).obj M)) N

@[reassoc]
theorem bimoduleHomComplexAdjunction_counit_precomp (p : Bimod B A) {M M' : LeftModule A}
    (f : M' ⟶ M) (N : LeftModule B) :
    InternalModule.rightTensorMap (𝟙 ((bimoduleTensorModuleFunctor p).obj M'))
        (moduleHomPrecomp f ((bimoduleHomModuleFunctor p).obj N)) ≫
      (bimoduleHomComplexAdjunction p M').counit.app N =
        InternalModule.rightTensorMap ((bimoduleTensorModuleFunctor p).map f)
            (𝟙 (moduleHomComplex M ((bimoduleHomModuleFunctor p).obj N))) ≫
          (bimoduleHomComplexAdjunction p M).counit.app N := by
  rw [bimoduleHomComplexAdjunction_counit, bimoduleHomComplexAdjunction_counit]
  rw [bimoduleTensorRightTensorIso_inv_naturality_assoc,
    bimoduleTensorRightTensorIso_inv_naturality_modules_assoc]
  have h := congrArg (bimoduleTensorModuleFunctor p).map (moduleHomEvaluation_precomp f ((bimoduleHomModuleFunctor p).obj N))
  simp only [Functor.map_comp] at h
  simpa only [Category.assoc] using
    congrArg (fun k =>
      (bimoduleTensorRightTensorIso p M' (moduleHomComplex M ((bimoduleHomModuleFunctor p).obj N))).inv ≫
        k ≫ (bimoduleTensorHomAdjunction p).counit.app N) h

@[reassoc]
theorem bimoduleHomComplexIso_precomp (p : Bimod B A) {M M' : LeftModule A}
    (f : M' ⟶ M) (N : LeftModule B) :
    moduleHomPrecomp f ((bimoduleHomModuleFunctor p).obj N) ≫ (bimoduleHomComplexIso p M' N).hom =
      (bimoduleHomComplexIso p M N).hom ≫ moduleHomPrecomp ((bimoduleTensorModuleFunctor p).map f) N := by
  apply (moduleTensorHomEquiv ((bimoduleTensorModuleFunctor p).obj M')
    (moduleHomComplex M ((bimoduleHomModuleFunctor p).obj N)) N).symm.injective
  change moduleTensorUncurry (moduleHomPrecomp f ((bimoduleHomModuleFunctor p).obj N) ≫
    (bimoduleHomComplexIso p M' N).hom) =
      moduleTensorUncurry ((bimoduleHomComplexIso p M N).hom ≫
        moduleHomPrecomp ((bimoduleTensorModuleFunctor p).map f) N)
  rw [moduleTensorUncurry_precomp, moduleTensorUncurry_source,
    bimoduleHomComplexIso_uncurry, bimoduleHomComplexIso_uncurry]
  exact bimoduleHomComplexAdjunction_counit_precomp p f N

def bimoduleHomComplexSourceFunctor (p : Bimod B A) :
    (LeftModule A)ᵒᵖ ⥤ LeftModule B ⥤ Complex.{u,u} R :=
  moduleHomFunctor A ⋙
    (Functor.whiskeringLeft (LeftModule B) (LeftModule A) (Complex.{u,u} R)).obj (bimoduleHomModuleFunctor p)

def bimoduleHomComplexBifunctorIso (p : Bimod B A) :
    bimoduleHomComplexSourceFunctor p ≅ (bimoduleTensorModuleFunctor p).op ⋙ moduleHomFunctor B :=
  NatIso.ofComponents (fun M => bimoduleHomComplexFunctorIso p M.unop) (by
    intro M M' f
    apply NatTrans.ext
    funext N
    exact bimoduleHomComplexIso_precomp p f.unop N)

end DGAlgebra
