import DGAlgebra.ModuleRelativeTensor
import MaoLuDGSupport.ComplexClosed
import MaoLuDGSupport.MonoidalOppositeRightModule
import MaoLuDGSupport.RightModuleOpposite

universe u
open CategoryTheory MonoidalOpposite
noncomputable section
namespace DGAlgebra
variable {R : Type u} [CommRing R] {A : Algebra R}

def relativeTensorRegularIso (M : RightModule A) : relativeTensor M (regularModule A) ≅ M.X :=
  (Bimod.forget (baseAlgebra R)).mapIso (Bimod.rightUnitorBimod M)

def rightRegularModule (A : Algebra R) : RightModule A :=
  InternalModule.toRightBimodObj A (Mod_.regular (mop A.X))

def rightRegularModuleOppositeIso (A : Algebra R) :
    (rightModuleToOpposite A).obj (rightRegularModule A) ≅ regularModule (oppositeAlgebra A) :=
  Iso.refl _

def regularRelativeTensorIso (N : LeftModule A) : relativeTensor (rightRegularModule A) N ≅ N.X :=
  (Bimod.forget A).mapIso (Bimod.leftUnitorBimod (InternalModule.toBimodObj A N))

end DGAlgebra
