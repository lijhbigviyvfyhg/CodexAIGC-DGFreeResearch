import MaoLuDGSupport.ComplexTensorHomAdjunction
import Mathlib.CategoryTheory.Closed.Monoidal

universe u
open CategoryTheory MonoidalCategory Limits
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

instance complexMonoidalClosed : MonoidalClosed (Complex.{u, u} R) where
  closed L := {
    rightAdj := linearHomCovariant L
    adj := (complexTensorRightHomAdjunction L).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight L).symm }

instance complexTensorRight_isLeftAdjoint (L : Complex.{u, u} R) :
    (tensorRight L).IsLeftAdjoint := (complexTensorRightHomAdjunction L).isLeftAdjoint

instance complexTensorLeft_preservesColimits (L : Complex.{u, u} R) :
    PreservesColimitsOfSize.{u, u} (tensorLeft L) := inferInstance

instance complexTensorRight_preservesColimits (L : Complex.{u, u} R) :
    PreservesColimitsOfSize.{u, u} (tensorRight L) := inferInstance

end DGAlgebra
