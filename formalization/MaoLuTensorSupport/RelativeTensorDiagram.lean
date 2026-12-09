import DGAlgebra.ModuleRelativeTensorFunctor
import MaoLuDGSupport.ComplexClosed
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

universe u
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorRelations (M : RightModule A) : LeftModule A ⥤ Complex.{u, u} R :=
  forgetModule A ⋙ tensorLeft (M.X ⊗ A.X)

def relativeTensorGenerators (M : RightModule A) : LeftModule A ⥤ Complex.{u, u} R :=
  forgetModule A ⋙ tensorLeft M.X

def relativeTensorRelationRight (M : RightModule A) : relativeTensorRelations M ⟶ relativeTensorGenerators M where
  app N := relativeTensorActionRight M N
  naturality {N N'} f := by
    change (M.X ⊗ A.X) ◁ f.hom ≫ M.actRight ▷ N'.X = M.actRight ▷ N.X ≫ M.X ◁ f.hom
    exact whisker_exchange M.actRight f.hom

def relativeTensorRelationLeft (M : RightModule A) : relativeTensorRelations M ⟶ relativeTensorGenerators M where
  app N := relativeTensorActionLeft M N
  naturality {N N'} f := by
    change (M.X ⊗ A.X) ◁ f.hom ≫
        ((α_ M.X A.X N'.X).hom ≫ M.X ◁ γ[A.X,N'.X]) =
      ((α_ M.X A.X N.X).hom ≫ M.X ◁ γ[A.X,N.X]) ≫ M.X ◁ f.hom
    rw [associator_naturality_right_assoc]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp, ← whiskerLeft_comp]
    exact congrArg ((α_ M.X A.X N.X).hom ≫ ·)
      (congrArg (M.X ◁ ·) (IsMod_Hom.smul_hom (A := A.X) (f := f.hom)).symm)

def relativeTensorProjection (M : RightModule A) : relativeTensorGenerators M ⟶ relativeTensorCovariant M where
  app N := relativeTensorπ M N
  naturality {N N'} f := by
    change M.X ◁ f.hom ≫ relativeTensorπ M N' = relativeTensorπ M N ≫ relativeTensorMap (𝟙 M) f
    rw [relativeTensorπ_map]
    simp only [Bimod.id_hom', id_tensorHom]

def relativeTensorFunctorCofork (M : RightModule A) :
    Cofork (relativeTensorRelationRight M) (relativeTensorRelationLeft M) :=
  Cofork.ofπ (relativeTensorProjection M) (by
    apply NatTrans.ext
    funext N
    exact relativeTensor_balanced M N)

def relativeTensorFunctorCoforkIsColimit (M : RightModule A) :
    IsColimit (relativeTensorFunctorCofork M) := by
  apply evaluationJointlyReflectsColimits
  intro N
  exact (isColimitMapCoconeCoforkEquiv ((evaluation (LeftModule A) (Complex.{u, u} R)).obj N)
    (relativeTensorFunctorCofork M).condition).symm
      (coequalizerIsCoequalizer (relativeTensorActionRight M N) (relativeTensorActionLeft M N))

end DGAlgebra
