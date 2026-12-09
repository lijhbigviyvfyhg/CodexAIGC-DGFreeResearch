import MaoLuCentralBimod.ScalarActions

namespace MaoLuCentralBimod
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuExt
open MaoLuBimod MaoLuDerivedTensor
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def centralTensor (M N : Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)) :
    Bimod (constantAlgebra (R := R) S) (constantAlgebra (R := R) S) := M.tensorBimod N

def centralTensorFunctor (M : LeftModule (constantAlgebra (R := R) S)) :
    LeftModule (constantAlgebra (R := R) S) ⥤ Complex R :=
  relativeTensorCovariant (forgetLeftActionObj (centralBimodule M))

def centralLeftTensorIso (M N : LeftModule (constantAlgebra (R := R) S)) :
    (centralTensor (centralBimodule M) (centralBimodule N)).X ≅ (centralTensorFunctor M).obj N :=
  underlyingTensorIso (centralBimodule M) (centralBimodule N) ≪≫
    (centralTensorFunctor M).mapIso (centralLeftIso N)

def shiftTensorUnderlyingIso (n m : ℤ) :
    (centralTensor (centralShift (R := R) (S := S) n) (centralShift (R := R) (S := S) m)).X ≅
      (centralShift (R := R) (S := S) (n+m)).X := by
  let A := constantAlgebra (R := R) S
  let M := forgetLeftActionObj (centralShift (R := R) (S := S) n)
  exact centralLeftTensorIso (shiftedRegular (R := R) (S := S) n) (shiftedRegular (R := R) (S := S) m) ≪≫
    (relativeTensorDGFunctor M).shiftIso (regularModule A) m ≪≫
    (shiftFunctor (Complex R) m).mapIso (relativeTensorRegularIso M) ≪≫
    (forgetModule A).mapIso (moduleShiftAddIso (regularModule A) n m).symm

end
end MaoLuCentralBimod
