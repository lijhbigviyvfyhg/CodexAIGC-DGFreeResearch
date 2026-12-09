import MaoLuTensorSupport.RelativeTensorDiagram
import MaoLuTensorSupport.FunctorColimitPreservation
import DGAlgebra.ModuleCoproducts

universe u v w
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

instance relativeTensorCovariant_preservesColimitsOfShape (M : RightModule A)
    (J : Type v) [Category.{w} J] [PreservesColimitsOfShape J (forgetModule A)] :
    PreservesColimitsOfShape J (relativeTensorCovariant M) := by
  apply preservesColimitsOfShape_of_functorColimit
    (parallelPair (relativeTensorRelationRight M) (relativeTensorRelationLeft M))
    (relativeTensorFunctorCofork M) (relativeTensorFunctorCoforkIsColimit M) J
  intro j
  cases j
  · exact inferInstanceAs (PreservesColimitsOfShape J (forgetModule A ⋙ tensorLeft (M.X ⊗ A.X)))
  · exact inferInstanceAs (PreservesColimitsOfShape J (forgetModule A ⋙ tensorLeft M.X))

instance relativeTensorCovariant_preservesCoproducts (M : RightModule A) :
    PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) (relativeTensorCovariant M) := inferInstance

def relativeTensorCoproductIso (M : RightModule A) {S : Type u} (N : S → LeftModule A) :
    relativeTensor M (∐ N) ≅ ∐ (fun s => relativeTensor M (N s)) :=
  PreservesCoproduct.iso (relativeTensorCovariant M) N

end DGAlgebra
