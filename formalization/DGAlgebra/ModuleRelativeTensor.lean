import DGAlgebra.Modules
import Mathlib.CategoryTheory.Monoidal.Bimod
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import DGAlgebra.InternalModuleBimod

/-! Relative tensor products of right and left DG modules as balanced coequalizers. -/

universe u
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

abbrev RightModule (A : Algebra R) := Bimod (baseAlgebra R) A

def forgetRightModule (A : Algebra R) : RightModule A ⥤ Complex.{u, u} R :=
  Bimod.forget (baseAlgebra R)

def relativeTensorActionRight (M : RightModule A) (N : LeftModule A) :
    (M.X ⊗ A.X) ⊗ N.X ⟶ M.X ⊗ N.X := M.actRight ▷ N.X

def relativeTensorActionLeft (M : RightModule A) (N : LeftModule A) :
    (M.X ⊗ A.X) ⊗ N.X ⟶ M.X ⊗ N.X :=
  (α_ M.X A.X N.X).hom ≫ M.X ◁ γ[A.X,N.X]

def relativeTensor (M : RightModule A) (N : LeftModule A) : Complex.{u, u} R :=
  Bimod.TensorBimod.X M (InternalModule.toBimodObj A N)

def relativeTensorπ (M : RightModule A) (N : LeftModule A) : M.X ⊗ N.X ⟶ relativeTensor M N :=
  coequalizer.π _ _

@[reassoc]
theorem relativeTensor_balanced (M : RightModule A) (N : LeftModule A) :
    relativeTensorActionRight M N ≫ relativeTensorπ M N =
      relativeTensorActionLeft M N ≫ relativeTensorπ M N := coequalizer.condition _ _

def relativeTensorDesc (M : RightModule A) (N : LeftModule A) {K : Complex.{u, u} R}
    (f : M.X ⊗ N.X ⟶ K)
    (hf : relativeTensorActionRight M N ≫ f = relativeTensorActionLeft M N ≫ f) :
    relativeTensor M N ⟶ K := coequalizer.desc f hf

@[reassoc (attr := simp)]
theorem relativeTensorπ_desc (M : RightModule A) (N : LeftModule A) {K : Complex.{u, u} R}
    (f : M.X ⊗ N.X ⟶ K)
    (hf : relativeTensorActionRight M N ≫ f = relativeTensorActionLeft M N ≫ f) :
    relativeTensorπ M N ≫ relativeTensorDesc M N f hf = f := coequalizer.π_desc _ _

theorem relativeTensor_hom_ext (M : RightModule A) (N : LeftModule A) {K : Complex.{u, u} R}
    {f g : relativeTensor M N ⟶ K}
    (h : relativeTensorπ M N ≫ f = relativeTensorπ M N ≫ g) : f = g :=
  coequalizer.hom_ext h

instance relativeTensorπ_epi (M : RightModule A) (N : LeftModule A) :
    Epi (relativeTensorπ M N) := inferInstanceAs (Epi (coequalizer.π _ _))

def relativeTensorHomEquiv (M : RightModule A) (N : LeftModule A) (K : Complex.{u, u} R) :
    (relativeTensor M N ⟶ K) ≃
      {f : M.X ⊗ N.X ⟶ K // relativeTensorActionRight M N ≫ f =
        relativeTensorActionLeft M N ≫ f} where
  toFun f := ⟨relativeTensorπ M N ≫ f, by
    rw [← Category.assoc, relativeTensor_balanced, Category.assoc]⟩
  invFun f := relativeTensorDesc M N f.val f.property
  left_inv f := relativeTensor_hom_ext M N (relativeTensorπ_desc M N _ _)
  right_inv f := Subtype.ext (relativeTensorπ_desc M N f.val f.property)

end DGAlgebra
