import MaoLuDGSupport.ModuleDerivedProducts
import MaoLuTensorSupport.ModuleDGFunctorCoproduct
import MaoLuTensorSupport.DerivedTensorHomAdjunction
import MaoLuTensorSupport.RelativeTensorRightCoproduct

universe u v w w'
open CategoryTheory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] (A : Algebra R)
  [HasDerivedCategory.{v} (ModuleCat.{u} R)]

instance LTensor_obj_isLeftAdjoint (X : HomotopyDerived (oppositeAlgebra A)) :
    ((LTensor A).obj X).IsLeftAdjoint := (LTensorHomAdjunction A X).isLeftAdjoint

instance derivedTensorHomRight_isRightAdjoint (X : HomotopyDerived (oppositeAlgebra A)) :
    (derivedTensorHomRight A X).IsRightAdjoint := (LTensorHomAdjunction A X).isRightAdjoint

instance LTensor_obj_preservesColimits (X : HomotopyDerived (oppositeAlgebra A)) :
    PreservesColimitsOfSize.{w',w} ((LTensor A).obj X) := inferInstance

instance derivedTensorHomRight_preservesLimits (X : HomotopyDerived (oppositeAlgebra A)) :
    PreservesLimitsOfSize.{w',w} (derivedTensorHomRight A X) := inferInstance

def LTensorCoproductIso (X : HomotopyDerived (oppositeAlgebra A)) {S : Type u}
    (Y : S → HomotopyDerived A) :
    ((LTensor A).obj X).obj (∐ Y) ≅ ∐ fun s => ((LTensor A).obj X).obj (Y s) :=
  PreservesCoproduct.iso ((LTensor A).obj X) Y

@[reassoc]
theorem LTensorCoproductIso_ι (X : HomotopyDerived (oppositeAlgebra A)) {S : Type u}
    (Y : S → HomotopyDerived A) (s : S) :
    ((LTensor A).obj X).map (Sigma.ι Y s) ≫ (LTensorCoproductIso A X Y).hom =
      Sigma.ι (fun s => ((LTensor A).obj X).obj (Y s)) s :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (isColimitOfHasCoproductOfPreservesColimit ((LTensor A).obj X) Y)
    (coproductIsCoproduct (fun s => ((LTensor A).obj X).obj (Y s))) ⟨s⟩

def derivedTensorHomProductIso (X : HomotopyDerived (oppositeAlgebra A)) {S : Type u}
    (K : S → DerivedCategory (ModuleCat R)) :
    (derivedTensorHomRight A X).obj (∏ᶜ K) ≅ ∏ᶜ fun s => (derivedTensorHomRight A X).obj (K s) :=
  PreservesProduct.iso (derivedTensorHomRight A X) K

instance relativeTensorHomotopyOppositeModel_preservesCoproductsOfShape
    (N : ModuleHomotopyCategory A) (S : Type u) :
    PreservesColimitsOfShape (Discrete S) (relativeTensorHomotopyOppositeModel N) :=
  ModuleDGFunctor.toHomotopy_preservesCoproductsOfShape (relativeTensorOppositeDGFunctor N.as) S

instance relativeTensorHomotopyFlip_preservesCoproductsOfShape
    (N : ModuleHomotopyCategory A) (S : Type u) :
    PreservesColimitsOfShape (Discrete S) ((relativeTensorHomotopyFunctor A).flip.obj N) :=
  preservesColimitsOfShape_of_natIso (relativeTensorHomotopyOppositeIso N).symm

instance projectiveDerivedSection_isLeftAdjoint : (projectiveDerivedSection A).IsLeftAdjoint :=
  (projectiveDerivedSectionAdjunction A).isLeftAdjoint

instance LTensor_flip_obj_preservesCoproductsOfShape (Y : HomotopyDerived A) (S : Type u) :
    PreservesColimitsOfShape (Discrete S) ((LTensor A).flip.obj Y) := by
  letI : PreservesColimitsOfShape (Discrete S) (LTensorOppositeModel A Y) := by
    dsimp only [LTensorOppositeModel]
    infer_instance
  exact preservesColimitsOfShape_of_natIso (LTensorOppositeModelIso A Y).symm

def LTensorRightCoproductIso (Y : HomotopyDerived A) {S : Type u}
    (X : S → HomotopyDerived (oppositeAlgebra A)) :
    ((LTensor A).flip.obj Y).obj (∐ X) ≅ ∐ fun s => ((LTensor A).flip.obj Y).obj (X s) :=
  PreservesCoproduct.iso ((LTensor A).flip.obj Y) X

end DGAlgebra
