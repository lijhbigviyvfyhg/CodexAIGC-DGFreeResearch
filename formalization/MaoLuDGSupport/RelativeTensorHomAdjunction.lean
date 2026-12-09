import MaoLuDGSupport.InternalModuleTensorHomEquiv
import DGAlgebra.ModuleRelativeTensorFunctor

universe u
open CategoryTheory MonoidalCategory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorHomModule (M : RightModule A) (K : Complex.{u, u} R) : LeftModule A :=
  InternalModule.tensorHomModule M K

def relativeTensorHomModuleFunctor (M : RightModule A) : Complex.{u, u} R ⥤ LeftModule A :=
  InternalModule.tensorHomModuleFunctor M

def relativeTensorHomAdjunctionEquiv (M : RightModule A) (N : LeftModule A) (K : Complex.{u, u} R) :
    (relativeTensor M N ⟶ K) ≃ (N ⟶ relativeTensorHomModule M K) :=
  InternalModule.tensorHomCoforkEquiv M N K

def relativeTensorHomAdjunction (M : RightModule A) :
    relativeTensorCovariant M ⊣ relativeTensorHomModuleFunctor M :=
  Adjunction.mkOfHomEquiv {
    homEquiv := relativeTensorHomAdjunctionEquiv M
    homEquiv_naturality_left_symm := by
      intro N' N K f g
      apply relativeTensor_hom_ext M N'
      change relativeTensorπ M N' ≫ (InternalModule.tensorHomCoforkEquiv M N' K).symm (f ≫ g) =
        relativeTensorπ M N' ≫ (relativeTensorMap (𝟙 M) f ≫
          (InternalModule.tensorHomCoforkEquiv M N K).symm g)
      rw [← Category.assoc, relativeTensorπ_map, Category.assoc]
      exact InternalModule.tensorHomCoforkEquiv_naturality_left_symm M K f g
    homEquiv_naturality_right := by
      intro N K L f g
      exact InternalModule.tensorHomCoforkEquiv_naturality_right M N f g }

instance relativeTensorCovariant_isLeftAdjoint (M : RightModule A) :
    (relativeTensorCovariant M).IsLeftAdjoint := (relativeTensorHomAdjunction M).isLeftAdjoint

end DGAlgebra
