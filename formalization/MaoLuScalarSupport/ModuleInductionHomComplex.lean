import MaoLuScalarSupport.ModuleInductionTensor
import MaoLuScalarSupport.ModuleTensorHomAdjunction

universe u
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A B : Algebra R}

def inductionHomComplexAdjunction (u : A ⟶ B) (M : LeftModule A) :
    InternalModule.tensorArgumentFunctor ((inductionModuleFunctor u).obj M) ⊣
      restrictScalars u ⋙ moduleHomCovariant M :=
  ((moduleTensorHomAdjunction M).comp (inductionModuleAdjunction u)).ofNatIsoLeft
    (inductionRightTensorFunctorIso u M).symm

def inductionHomComplexFunctorIso (u : A ⟶ B) (M : LeftModule A) :
    restrictScalars u ⋙ moduleHomCovariant M ≅
      moduleHomCovariant ((inductionModuleFunctor u).obj M) :=
  (inductionHomComplexAdjunction u M).rightAdjointUniq
    (moduleTensorHomAdjunction ((inductionModuleFunctor u).obj M))

def inductionHomComplexIso (u : A ⟶ B) (M : LeftModule A) (N : LeftModule B) :
    moduleHomComplex M ((restrictScalars u).obj N) ≅
      moduleHomComplex ((inductionModuleFunctor u).obj M) N :=
  (inductionHomComplexFunctorIso u M).app N

@[reassoc]
theorem inductionHomComplexIso_postcomp (u : A ⟶ B) (M : LeftModule A)
    {N N' : LeftModule B} (f : N ⟶ N') :
    moduleHomPostcomp M ((restrictScalars u).map f) ≫ (inductionHomComplexIso u M N').hom =
      (inductionHomComplexIso u M N).hom ≫
        moduleHomPostcomp ((inductionModuleFunctor u).obj M) f :=
  (inductionHomComplexFunctorIso u M).hom.naturality f

end DGAlgebra
