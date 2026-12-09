import MaoLuTensorSupport.RelativeTensorCoproduct
import MaoLuTensorSupport.RelativeTensorOppositeDGFunctor

universe u v w
open CategoryTheory MonoidalCategory Limits
open scoped Mon_Class Mod_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

instance forgetRightModule_preservesCoproductsOfShape (S : Type u) :
    PreservesColimitsOfShape (Discrete S) (forgetRightModule A) :=
  preservesColimitsOfShape_of_natIso (rightModuleToOppositeForgetIso A)

def relativeTensorRightRelations (N : LeftModule A) : RightModule A ⥤ Complex.{u, u} R :=
  forgetRightModule A ⋙ tensorRight A.X ⋙ tensorRight N.X

def relativeTensorRightGenerators (N : LeftModule A) : RightModule A ⥤ Complex.{u, u} R :=
  forgetRightModule A ⋙ tensorRight N.X

def relativeTensorRightRelationRight (N : LeftModule A) :
    relativeTensorRightRelations N ⟶ relativeTensorRightGenerators N where
  app M := relativeTensorActionRight M N
  naturality {M M'} f := by
    change (f.hom ▷ A.X ▷ N.X) ≫ (M'.actRight ▷ N.X) =
      (M.actRight ▷ N.X) ≫ (f.hom ▷ N.X)
    simpa only [comp_whiskerRight] using congrArg (· ▷ N.X) f.right_act_hom.symm

def relativeTensorRightRelationLeft (N : LeftModule A) :
    relativeTensorRightRelations N ⟶ relativeTensorRightGenerators N where
  app M := relativeTensorActionLeft M N
  naturality {M M'} f := by
    change (f.hom ▷ A.X ▷ N.X) ≫ ((α_ M'.X A.X N.X).hom ≫ M'.X ◁ γ[A.X,N.X]) =
      ((α_ M.X A.X N.X).hom ≫ M.X ◁ γ[A.X,N.X]) ≫ (f.hom ▷ N.X)
    rw [associator_naturality_left_assoc]
    rw [← whisker_exchange, Category.assoc]

def relativeTensorRightProjection (N : LeftModule A) :
    relativeTensorRightGenerators N ⟶ (relativeTensorFunctor A).flip.obj N where
  app M := relativeTensorπ M N
  naturality {M M'} f := by
    change (f.hom ▷ N.X) ≫ relativeTensorπ M' N = relativeTensorπ M N ≫ relativeTensorMap f (𝟙 N)
    rw [relativeTensorπ_map]
    simp only [Mod_.id_hom', tensorHom_id]

def relativeTensorRightFunctorCofork (N : LeftModule A) :
    Cofork (relativeTensorRightRelationRight N) (relativeTensorRightRelationLeft N) :=
  Cofork.ofπ (relativeTensorRightProjection N) (by
    apply NatTrans.ext
    funext M
    exact relativeTensor_balanced M N)

def relativeTensorRightFunctorCoforkIsColimit (N : LeftModule A) :
    IsColimit (relativeTensorRightFunctorCofork N) := by
  apply evaluationJointlyReflectsColimits
  intro M
  exact (isColimitMapCoconeCoforkEquiv ((evaluation (RightModule A) (Complex.{u, u} R)).obj M)
    (relativeTensorRightFunctorCofork N).condition).symm
      (coequalizerIsCoequalizer (relativeTensorActionRight M N) (relativeTensorActionLeft M N))

instance relativeTensorRight_preservesColimitsOfShape (N : LeftModule A)
    (J : Type v) [Category.{w} J] [PreservesColimitsOfShape J (forgetRightModule A)] :
    PreservesColimitsOfShape J ((relativeTensorFunctor A).flip.obj N) := by
  apply preservesColimitsOfShape_of_functorColimit
    (parallelPair (relativeTensorRightRelationRight N) (relativeTensorRightRelationLeft N))
    (relativeTensorRightFunctorCofork N) (relativeTensorRightFunctorCoforkIsColimit N) J
  intro j
  cases j
  · exact inferInstanceAs (PreservesColimitsOfShape J
      (forgetRightModule A ⋙ tensorRight A.X ⋙ tensorRight N.X))
  · exact inferInstanceAs (PreservesColimitsOfShape J (forgetRightModule A ⋙ tensorRight N.X))

instance relativeTensorOppositeDGFunctor_preservesCoproductsOfShape (N : LeftModule A) (S : Type u) :
    PreservesColimitsOfShape (Discrete S) (relativeTensorOppositeDGFunctor N).toFunctor := by
  change PreservesColimitsOfShape (Discrete S)
    ((rightModuleOppositeEquivalence A).inverse ⋙ (relativeTensorFunctor A).flip.obj N)
  infer_instance

end DGAlgebra
