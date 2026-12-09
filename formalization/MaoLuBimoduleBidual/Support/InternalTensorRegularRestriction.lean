import MaoLuBimoduleBidual.Support.InternalTensorRegularModule
import DGAlgebra.ModuleFree
import MaoLuDGSupport.ComplexSymmetric

/-! The restricted tensor regular module is the actual free module on the other factor. -/

universe u
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Mon_Class
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R]

def tensorRegularRestrictLeftIso (A B : Algebra R) :
    (restrictScalars (InternalModule.tensorMonoidLeft A B)).obj (regularModule (A ⊗ B)) ≅
      freeModule A B.X := InternalModule.tensorRegularRestrictLeftIso A B

end DGAlgebra
