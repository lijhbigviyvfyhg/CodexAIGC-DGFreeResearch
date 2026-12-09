import MaoLuTensorSupport.RelativeTensorRightTensor
import MaoLuScalarSupport.ModuleTensorHomAdjunction
import MaoLuDGSupport.ModuleCofreeAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique

universe u
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

@[reassoc]
theorem relativeTensorRightTensorHom_naturality (M : RightModule A) (N : LeftModule A)
    {T S : Complex.{u,u} R} (f : T ⟶ S) :
    (relativeTensor M N ◁ f) ≫ relativeTensorRightTensorHom M N S =
      relativeTensorRightTensorHom M N T ≫
        relativeTensorMap (𝟙 M) (InternalModule.rightTensorMap (𝟙 N) f) := by
  apply Cofork.IsColimit.hom_ext (relativeTensorRightTensorCoforkIsColimit M N T)
  change (relativeTensorπ M N ▷ T) ≫ ((relativeTensor M N ◁ f) ≫ relativeTensorRightTensorHom M N S) =
    (relativeTensorπ M N ▷ T) ≫ (relativeTensorRightTensorHom M N T ≫
      relativeTensorMap (𝟙 M) (InternalModule.rightTensorMap (𝟙 N) f))
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, relativeTensorRightTensorHom_π]
  rw [relativeTensorRightTensorHom_π_assoc, relativeTensorπ_map]
  simp only [Bimod.id_hom', InternalModule.rightTensorMap, Mod_.Hom.mk'_hom, Mod_.id_hom',
    id_tensorHom]
  exact associator_naturality_right_assoc _ _ f _

def relativeTensorRightTensorFunctorIso (M : RightModule A) (N : LeftModule A) :
    tensorLeft (relativeTensor M N) ≅ InternalModule.tensorArgumentFunctor N ⋙ relativeTensorCovariant M :=
  NatIso.ofComponents (relativeTensorRightTensorIso M N) (by
    intro T S f
    exact relativeTensorRightTensorHom_naturality M N f)

def relativeTensorHomComplexAdjunction (M : RightModule A) (N : LeftModule A) :
    tensorLeft (relativeTensor M N) ⊣ relativeTensorHomModuleFunctor M ⋙ moduleHomCovariant N :=
  ((moduleTensorHomAdjunction N).comp (relativeTensorHomAdjunction M)).ofNatIsoLeft
    (relativeTensorRightTensorFunctorIso M N).symm

def relativeTensorHomComplexFunctorIso (M : RightModule A) (N : LeftModule A) :
    relativeTensorHomModuleFunctor M ⋙ moduleHomCovariant N ≅ linearHomCovariant (relativeTensor M N) :=
  (relativeTensorHomComplexAdjunction M N).rightAdjointUniq (ihom.adjunction (relativeTensor M N))

def relativeTensorHomComplexIso (M : RightModule A) (N : LeftModule A) (K : Complex.{u,u} R) :
    moduleHomComplex N (relativeTensorHomModule M K) ≅ linearHomComplex (relativeTensor M N) K :=
  (relativeTensorHomComplexFunctorIso M N).app K

@[reassoc]
theorem relativeTensorHomComplexIso_postcomp (M : RightModule A) (N : LeftModule A)
    {K L : Complex.{u,u} R} (f : K ⟶ L) :
    moduleHomPostcomp N ((relativeTensorHomModuleFunctor M).map f) ≫
        (relativeTensorHomComplexIso M N L).hom =
      (relativeTensorHomComplexIso M N K).hom ≫ linearHomPostcomp (relativeTensor M N) f :=
  (relativeTensorHomComplexFunctorIso M N).hom.naturality f

def cofreeHomComplexFunctorIso (N : LeftModule A) :
    cofreeModuleFunctor A ⋙ moduleHomCovariant N ≅ linearHomCovariant N.X :=
  relativeTensorHomComplexFunctorIso (rightRegularModule A) N ≪≫
    (linearHomFunctor (R := R)).mapIso (regularRelativeTensorIso N).symm.op

def cofreeHomComplexIso (N : LeftModule A) (K : Complex.{u,u} R) :
    moduleHomComplex N (cofreeModule A K) ≅ linearHomComplex N.X K :=
  (cofreeHomComplexFunctorIso N).app K

end DGAlgebra
