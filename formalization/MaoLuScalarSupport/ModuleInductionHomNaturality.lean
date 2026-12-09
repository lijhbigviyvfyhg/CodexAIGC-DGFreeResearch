import MaoLuScalarSupport.ModuleInductionHomComplex
import MaoLuScalarSupport.ModuleTensorUncurryNaturality
import MaoLuScalarSupport.AdjunctionTransportCounit

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

theorem inductionHomComplexAdjunction_counit (u : A ⟶ B) (M : LeftModule A) (N : LeftModule B) :
    (inductionHomComplexAdjunction u M).counit.app N =
      (inductionRightTensorIso u M (moduleHomComplex M ((restrictScalars u).obj N))).inv ≫
        (inductionModuleFunctor u).map (moduleHomEvaluation M ((restrictScalars u).obj N)) ≫
          (inductionModuleAdjunction u).counit.app N := by
  rw [inductionHomComplexAdjunction, adjunctionOfNatIsoLeft_counit, Adjunction.comp_counit_app,
    moduleTensorHomAdjunction_counit]
  simp only [Iso.symm_inv, inductionRightTensorFunctorIso, NatIso.ofComponents_hom_app,
    Functor.comp_obj, moduleHomCovariant]
  rfl

theorem inductionHomComplexIso_uncurry (u : A ⟶ B) (M : LeftModule A) (N : LeftModule B) :
    moduleTensorUncurry (inductionHomComplexIso u M N).hom =
      (inductionHomComplexAdjunction u M).counit.app N := by
  simpa only [moduleTensorHomAdjunction_homEquiv_symm] using
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (inductionHomComplexAdjunction u M)
      (moduleTensorHomAdjunction ((inductionModuleFunctor u).obj M)) N

@[reassoc]
theorem inductionHomComplexAdjunction_counit_precomp (u : A ⟶ B) {M M' : LeftModule A}
    (f : M' ⟶ M) (N : LeftModule B) :
    InternalModule.rightTensorMap (𝟙 ((inductionModuleFunctor u).obj M'))
        (moduleHomPrecomp f ((restrictScalars u).obj N)) ≫
      (inductionHomComplexAdjunction u M').counit.app N =
        InternalModule.rightTensorMap ((inductionModuleFunctor u).map f)
            (𝟙 (moduleHomComplex M ((restrictScalars u).obj N))) ≫
          (inductionHomComplexAdjunction u M).counit.app N := by
  rw [inductionHomComplexAdjunction_counit, inductionHomComplexAdjunction_counit]
  rw [inductionRightTensorIso_inv_naturality_assoc,
    inductionRightTensorIso_inv_naturality_modules_assoc]
  have h := congrArg (inductionModuleFunctor u).map (moduleHomEvaluation_precomp f ((restrictScalars u).obj N))
  simp only [Functor.map_comp] at h
  simpa only [Category.assoc] using
    congrArg (fun k =>
      (inductionRightTensorIso u M' (moduleHomComplex M ((restrictScalars u).obj N))).inv ≫
        k ≫ (inductionModuleAdjunction u).counit.app N) h

@[reassoc]
theorem inductionHomComplexIso_precomp (u : A ⟶ B) {M M' : LeftModule A}
    (f : M' ⟶ M) (N : LeftModule B) :
    moduleHomPrecomp f ((restrictScalars u).obj N) ≫ (inductionHomComplexIso u M' N).hom =
      (inductionHomComplexIso u M N).hom ≫ moduleHomPrecomp ((inductionModuleFunctor u).map f) N := by
  apply (moduleTensorHomEquiv ((inductionModuleFunctor u).obj M')
    (moduleHomComplex M ((restrictScalars u).obj N)) N).symm.injective
  change moduleTensorUncurry (moduleHomPrecomp f ((restrictScalars u).obj N) ≫
    (inductionHomComplexIso u M' N).hom) =
      moduleTensorUncurry ((inductionHomComplexIso u M N).hom ≫
        moduleHomPrecomp ((inductionModuleFunctor u).map f) N)
  rw [moduleTensorUncurry_precomp, moduleTensorUncurry_source,
    inductionHomComplexIso_uncurry, inductionHomComplexIso_uncurry]
  exact inductionHomComplexAdjunction_counit_precomp u f N

def inductionHomComplexSourceFunctor (u : A ⟶ B) :
    (LeftModule A)ᵒᵖ ⥤ LeftModule B ⥤ Complex.{u,u} R :=
  moduleHomFunctor A ⋙
    (Functor.whiskeringLeft (LeftModule B) (LeftModule A) (Complex.{u,u} R)).obj (restrictScalars u)

def inductionHomComplexBifunctorIso (u : A ⟶ B) :
    inductionHomComplexSourceFunctor u ≅ (inductionModuleFunctor u).op ⋙ moduleHomFunctor B :=
  NatIso.ofComponents (fun M => inductionHomComplexFunctorIso u M.unop) (by
    intro M M' f
    apply NatTrans.ext
    funext N
    exact inductionHomComplexIso_precomp u f.unop N)

end DGAlgebra
