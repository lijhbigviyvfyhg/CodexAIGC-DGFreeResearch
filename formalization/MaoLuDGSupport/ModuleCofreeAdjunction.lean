import MaoLuDGSupport.RelativeTensorRegular
import MaoLuDGSupport.RelativeTensorHomAdjunction
import MaoLuDGSupport.RelativeTensorHomLinear

universe u
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

@[reassoc]
theorem relativeTensorπ_regularRelativeTensorIso (N : LeftModule A) :
    relativeTensorπ (rightRegularModule A) N ≫ (regularRelativeTensorIso N).hom = γ[A.X,N.X] :=
  coequalizer.π_desc _ _

def regularRelativeTensorFunctorIso (A : Algebra R) :
    relativeTensorCovariant (rightRegularModule A) ≅ forgetModule A :=
  NatIso.ofComponents regularRelativeTensorIso (by
    intro M N f
    apply relativeTensor_hom_ext (rightRegularModule A) M
    change relativeTensorπ (rightRegularModule A) M ≫
        (relativeTensorMap (𝟙 (rightRegularModule A)) f ≫ (regularRelativeTensorIso N).hom) =
      relativeTensorπ (rightRegularModule A) M ≫ ((regularRelativeTensorIso M).hom ≫ f.hom)
    rw [← Category.assoc, relativeTensorπ_map, Category.assoc,
      relativeTensorπ_regularRelativeTensorIso, ← Category.assoc, relativeTensorπ_regularRelativeTensorIso]
    change (𝟙 A.X ⊗ₘ f.hom) ≫ γ[A.X,N.X] = γ[A.X,M.X] ≫ f.hom
    rw [id_tensorHom]
    exact (IsMod_Hom.smul_hom (A := A.X) (f := f.hom)).symm)

def cofreeModuleFunctor (A : Algebra R) : Complex.{u, u} R ⥤ LeftModule A :=
  relativeTensorHomModuleFunctor (rightRegularModule A)

def cofreeModule (A : Algebra R) (K : Complex.{u, u} R) : LeftModule A := (cofreeModuleFunctor A).obj K

def cofreeModuleAdjunction (A : Algebra R) : forgetModule A ⊣ cofreeModuleFunctor A :=
  (relativeTensorHomAdjunction (rightRegularModule A)).ofNatIsoLeft (regularRelativeTensorFunctorIso A)

instance cofreeModuleFunctor_additive (A : Algebra R) : (cofreeModuleFunctor A).Additive :=
  relativeTensorHomModuleFunctor_additive (rightRegularModule A)

instance cofreeModuleFunctor_linear (A : Algebra R) : (cofreeModuleFunctor A).Linear R :=
  relativeTensorHomModuleFunctor_linear (rightRegularModule A)

theorem cofreeModule_X (K : Complex.{u, u} R) : (cofreeModule A K).X = linearHomComplex A.X K := rfl

def cofreeModuleHomLinearEquiv (N : LeftModule A) (K : Complex.{u, u} R) :
    (N ⟶ cofreeModule A K) ≃ₗ[R] (N.X ⟶ K) :=
  (adjunctionHomLinearEquiv R (cofreeModuleAdjunction A) N K).symm

end DGAlgebra
