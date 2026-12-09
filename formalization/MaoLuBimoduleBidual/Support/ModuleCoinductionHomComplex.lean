import MaoLuBimoduleBidual.Support.ModuleCoinduction
import MaoLuScalarSupport.InternalModuleRestrictionTensor
import MaoLuScalarSupport.ModuleTensorUncurryNaturality
import MaoLuScalarSupport.AdjunctionTransportCounit

universe u
set_option maxHeartbeats 400000
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def restrictScalarsTensorArgumentIso (u : A ⟶ B) (N : LeftModule B) :
    InternalModule.tensorArgumentFunctor ((restrictScalars u).obj N) ≅
      InternalModule.tensorArgumentFunctor N ⋙ restrictScalars u :=
  NatIso.ofComponents (fun T => (InternalModule.restrictRightTensorIso u N T).symm) (by
    intro T S f
    apply Mod_.hom_ext
    change (𝟙 N.X ⊗ₘ f) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 N.X ⊗ₘ f)
    rw [Category.comp_id, Category.id_comp])

@[reassoc]
theorem restrictScalarsTensorIso_inv_naturality (u : A ⟶ B) (N : LeftModule B)
    {T S : Complex.{u,u} R} (f : T ⟶ S) :
    InternalModule.rightTensorMap (𝟙 ((restrictScalars u).obj N)) f ≫
      (InternalModule.restrictRightTensorIso u N S).inv =
        (InternalModule.restrictRightTensorIso u N T).inv ≫
          (restrictScalars u).map (InternalModule.rightTensorMap (𝟙 N) f) :=
  (restrictScalarsTensorArgumentIso u N).hom.naturality f

@[reassoc]
theorem restrictScalarsTensorIso_inv_naturality_modules (u : A ⟶ B) {N N' : LeftModule B}
    (f : N ⟶ N') (T : Complex.{u,u} R) :
    InternalModule.rightTensorMap ((restrictScalars u).map f) (𝟙 T) ≫
      (InternalModule.restrictRightTensorIso u N' T).inv =
        (InternalModule.restrictRightTensorIso u N T).inv ≫
          (restrictScalars u).map (InternalModule.rightTensorMap f (𝟙 T)) := by
  apply Mod_.hom_ext
  change (f.hom ⊗ₘ 𝟙 T) ≫ 𝟙 _ = 𝟙 _ ≫ (f.hom ⊗ₘ 𝟙 T)
  rw [Category.comp_id, Category.id_comp]

def coinductionHomComplexAdjunction (u : A ⟶ B) (N : LeftModule B) :
    InternalModule.tensorArgumentFunctor ((restrictScalars u).obj N) ⊣
      coinductionModuleFunctor u ⋙ moduleHomCovariant N :=
  ((moduleTensorHomAdjunction N).comp (coinductionModuleAdjunction u)).ofNatIsoLeft
    (restrictScalarsTensorArgumentIso u N).symm

def coinductionHomComplexFunctorIso (u : A ⟶ B) (N : LeftModule B) :
    coinductionModuleFunctor u ⋙ moduleHomCovariant N ≅ moduleHomCovariant ((restrictScalars u).obj N) :=
  (coinductionHomComplexAdjunction u N).rightAdjointUniq
    (moduleTensorHomAdjunction ((restrictScalars u).obj N))

def coinductionHomComplexIso (u : A ⟶ B) (N : LeftModule B) (M : LeftModule A) :
    moduleHomComplex N ((coinductionModuleFunctor u).obj M) ≅
      moduleHomComplex ((restrictScalars u).obj N) M :=
  (coinductionHomComplexFunctorIso u N).app M

@[reassoc]
theorem coinductionHomComplexIso_postcomp (u : A ⟶ B) (N : LeftModule B)
    {M M' : LeftModule A} (g : M ⟶ M') :
    moduleHomPostcomp N ((coinductionModuleFunctor u).map g) ≫ (coinductionHomComplexIso u N M').hom =
      (coinductionHomComplexIso u N M).hom ≫ moduleHomPostcomp ((restrictScalars u).obj N) g :=
  (coinductionHomComplexFunctorIso u N).hom.naturality g

theorem coinductionHomComplexAdjunction_counit (u : A ⟶ B) (N : LeftModule B) (M : LeftModule A) :
    (coinductionHomComplexAdjunction u N).counit.app M =
      (InternalModule.restrictRightTensorIso u N (moduleHomComplex N ((coinductionModuleFunctor u).obj M))).inv ≫
        (restrictScalars u).map (moduleHomEvaluation N ((coinductionModuleFunctor u).obj M)) ≫
          (coinductionModuleAdjunction u).counit.app M := by
  rw [coinductionHomComplexAdjunction, adjunctionOfNatIsoLeft_counit, Adjunction.comp_counit_app,
    moduleTensorHomAdjunction_counit]
  simp only [Iso.symm_inv, restrictScalarsTensorArgumentIso, NatIso.ofComponents_hom_app,
    Functor.comp_obj, moduleHomCovariant]
  rfl

theorem coinductionHomComplexIso_uncurry (u : A ⟶ B) (N : LeftModule B) (M : LeftModule A) :
    moduleTensorUncurry (coinductionHomComplexIso u N M).hom =
      (coinductionHomComplexAdjunction u N).counit.app M := by
  simpa only [moduleTensorHomAdjunction_homEquiv_symm] using
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app (coinductionHomComplexAdjunction u N)
      (moduleTensorHomAdjunction ((restrictScalars u).obj N)) M

@[reassoc]
theorem coinductionHomComplexAdjunction_counit_precomp (u : A ⟶ B) {N N' : LeftModule B}
    (f : N' ⟶ N) (M : LeftModule A) :
    InternalModule.rightTensorMap (𝟙 ((restrictScalars u).obj N'))
        (moduleHomPrecomp f ((coinductionModuleFunctor u).obj M)) ≫
      (coinductionHomComplexAdjunction u N').counit.app M =
        InternalModule.rightTensorMap ((restrictScalars u).map f)
            (𝟙 (moduleHomComplex N ((coinductionModuleFunctor u).obj M))) ≫
          (coinductionHomComplexAdjunction u N).counit.app M := by
  rw [coinductionHomComplexAdjunction_counit, coinductionHomComplexAdjunction_counit]
  rw [restrictScalarsTensorIso_inv_naturality_assoc,
    restrictScalarsTensorIso_inv_naturality_modules_assoc]
  have h := congrArg (restrictScalars u).map (moduleHomEvaluation_precomp f ((coinductionModuleFunctor u).obj M))
  simp only [Functor.map_comp] at h
  simpa only [Category.assoc] using
    congrArg (fun k =>
      (InternalModule.restrictRightTensorIso u N' (moduleHomComplex N ((coinductionModuleFunctor u).obj M))).inv ≫
        k ≫ (coinductionModuleAdjunction u).counit.app M) h

@[reassoc]
theorem coinductionHomComplexIso_precomp (u : A ⟶ B) {N N' : LeftModule B}
    (f : N' ⟶ N) (M : LeftModule A) :
    moduleHomPrecomp f ((coinductionModuleFunctor u).obj M) ≫ (coinductionHomComplexIso u N' M).hom =
      (coinductionHomComplexIso u N M).hom ≫ moduleHomPrecomp ((restrictScalars u).map f) M := by
  apply (moduleTensorHomEquiv ((restrictScalars u).obj N')
    (moduleHomComplex N ((coinductionModuleFunctor u).obj M)) M).symm.injective
  change moduleTensorUncurry (moduleHomPrecomp f ((coinductionModuleFunctor u).obj M) ≫
    (coinductionHomComplexIso u N' M).hom) =
      moduleTensorUncurry ((coinductionHomComplexIso u N M).hom ≫ moduleHomPrecomp ((restrictScalars u).map f) M)
  rw [moduleTensorUncurry_precomp, moduleTensorUncurry_source,
    coinductionHomComplexIso_uncurry, coinductionHomComplexIso_uncurry]
  exact coinductionHomComplexAdjunction_counit_precomp u f M

def coinductionHomComplexSourceFunctor (u : A ⟶ B) :
    (LeftModule B)ᵒᵖ ⥤ LeftModule A ⥤ Complex.{u,u} R :=
  moduleHomFunctor B ⋙
    (Functor.whiskeringLeft (LeftModule A) (LeftModule B) (Complex.{u,u} R)).obj (coinductionModuleFunctor u)

def coinductionHomComplexBifunctorIso (u : A ⟶ B) :
    coinductionHomComplexSourceFunctor u ≅ (restrictScalars u).op ⋙ moduleHomFunctor A :=
  NatIso.ofComponents (fun N => coinductionHomComplexFunctorIso u N.unop) (by
    intro N N' f
    apply NatTrans.ext
    funext M
    exact coinductionHomComplexIso_precomp u f.unop M)

end DGAlgebra
