import MaoLuDGSupport.MonoidalFunctorModuleReflect
import MaoLuDGSupport.MonoidalOppositeRightModule
import MaoLuDGSupport.OppositeAlgebra
import DGAlgebra.ModuleRelativeTensor

universe u
open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)

def rightModuleToOpposite : RightModule A ⥤ LeftModule (oppositeAlgebra A) :=
  InternalModule.fromRightBimod A ⋙
    InternalModule.mapMonoidal (unmopFunctor (Complex.{u, u} R))
      ((Mon_Class.mopEquiv (Complex.{u, u} R)).functor.obj A)

instance rightModuleToOpposite_isEquivalence : (rightModuleToOpposite A).IsEquivalence := by
  letI : (InternalModule.fromRightBimod A).IsEquivalence :=
    inferInstanceAs (InternalModule.rightBimodEquivalence A).inverse.IsEquivalence
  letI : (unmopFunctor (Complex.{u, u} R)).IsEquivalence :=
    inferInstanceAs (MonoidalOpposite.unmopEquiv (Complex.{u, u} R)).functor.IsEquivalence
  letI := InternalModule.mapMonoidal_isEquivalence (unmopFunctor (Complex.{u, u} R))
    ((Mon_Class.mopEquiv (Complex.{u, u} R)).functor.obj A)
  exact inferInstanceAs ((InternalModule.fromRightBimod A ⋙
    InternalModule.mapMonoidal (unmopFunctor (Complex.{u, u} R))
      ((Mon_Class.mopEquiv (Complex.{u, u} R)).functor.obj A)).IsEquivalence)

def rightModuleOppositeEquivalence : RightModule A ≌ LeftModule (oppositeAlgebra A) :=
  (rightModuleToOpposite A).asEquivalence

theorem rightModuleToOpposite_X (M : RightModule A) :
    ((rightModuleToOpposite A).obj M).X = M.X := rfl

theorem rightModuleToOpposite_map_hom {M N : RightModule A} (f : M ⟶ N) :
    ((rightModuleToOpposite A).map f).hom = f.hom := rfl

theorem rightModuleToOpposite_action (M : RightModule A) :
    γ[(oppositeAlgebra A).X,((rightModuleToOpposite A).obj M).X] =
      (β_ A.X M.X).hom ≫ M.actRight := rfl

def rightModuleToOppositeForgetIso :
    rightModuleToOpposite A ⋙ forgetModule (oppositeAlgebra A) ≅ forgetRightModule A :=
  Iso.refl _

end DGAlgebra
