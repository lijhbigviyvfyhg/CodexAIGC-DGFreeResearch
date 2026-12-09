import MaoLuTensorSupport.ModuleProjectiveSectionLinear
import MaoLuTensorSupport.ModuleDGFunctorHomotopyLinear
import MaoLuTensorSupport.ComplexDerivedLinear
import MaoLuTensorSupport.ModuleLTensorTriangulated

universe u v
open CategoryTheory
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

instance relativeTensorHomotopyCovariant_linear (M : RightModule A) :
    (relativeTensorHomotopyCovariant M).Linear R :=
  ModuleDGFunctor.toHomotopy_linear (relativeTensorDGFunctor M)

instance relativeTensorHomotopyFunctor_obj_linear (M : ModuleHomotopyCategory (oppositeAlgebra A)) :
    ((relativeTensorHomotopyFunctor A).obj M).Linear R :=
  relativeTensorHomotopyCovariant_linear ((rightModuleOppositeEquivalence A).inverse.obj M.as)

instance relativeTensorHomotopyOppositeModel_linear (N : ModuleHomotopyCategory A) :
    (relativeTensorHomotopyOppositeModel N).Linear R :=
  ModuleDGFunctor.toHomotopy_linear (relativeTensorOppositeDGFunctor N.as)

instance relativeTensorHomotopyFunctor_flip_obj_linear (N : ModuleHomotopyCategory A) :
    ((relativeTensorHomotopyFunctor A).flip.obj N).Linear R :=
  Functor.linear_of_iso _ (relativeTensorHomotopyOppositeIso N).symm

variable (A) [HasDerivedCategory.{v} (ModuleCat.{u} R)]

instance LTensorCovariantModel_linear (X : HomotopyDerived (oppositeAlgebra A)) :
    (LTensorCovariantModel A X).Linear R := by
  dsimp only [LTensorCovariantModel]
  infer_instance

instance LTensor_obj_linear (X : HomotopyDerived (oppositeAlgebra A)) :
    ((LTensor A).obj X).Linear R :=
  Functor.linear_of_iso _ (LTensorCovariantModelIso A X).symm

instance LTensorOppositeModel_linear (Y : HomotopyDerived A) :
    (LTensorOppositeModel A Y).Linear R := by
  dsimp only [LTensorOppositeModel]
  infer_instance

instance LTensor_flip_obj_linear (Y : HomotopyDerived A) :
    ((LTensor A).flip.obj Y).Linear R :=
  Functor.linear_of_iso _ (LTensorOppositeModelIso A Y).symm


instance LTensor_linear : (LTensor A).Linear R where
  map_smul f r := by
    apply NatTrans.ext
    funext Y
    exact ((LTensor A).flip.obj Y).map_smul r f

end DGAlgebra
