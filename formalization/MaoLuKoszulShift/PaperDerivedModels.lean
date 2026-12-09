import MaoLuKoszulShift.DerivedModels
import MaoLuKoszulFunctors.PaperInjectiveTargets
namespace MaoLuKoszulShift
open CategoryTheory DGAlgebra MaoLuBimod MaoLuDual
open MaoLuDG MaoLuExt MaoLuKoszulDual MaoLuKoszulFunctors MaoLuKoszulBimodules
noncomputable section
def koszulShiftRegularModel1 (k : Type) [Field k] (n : ℤ) :=
  derivedHomShiftOnProjective (koszulBimodule1 k) (regularModule (dgAlgebra (data1 k)))
    (isKProjective_regularModule _) n

def koszulConeRegularModel1 (k : Type) [Field k] (f : (regularModule (dgAlgebra (data1 k))) ⟶ (regularModule (dgAlgebra (data1 k)))) :=
  derivedHomConeOnProjectives (koszulBimodule1 k) f
    (isKProjective_regularModule _) (isKProjective_regularModule _)

def koszulReverseShiftModel1 (k : Type) [Field k]
    (N : LeftModule (opposite (constantAlgebra (R := k) (Truncated k 3)))) (n : ℤ) :=
  derivedHomShiftOnInjective (oppositeBimodule (koszulBimodule1 k))
    (koszulOppositeTarget1_isKInjective k) N n

def koszulReverseConeModel1 (k : Type) [Field k]
    {N N' : LeftModule (opposite (constantAlgebra (R := k) (Truncated k 3)))} (f : N ⟶ N') :=
  derivedHomConeOnInjective (oppositeBimodule (koszulBimodule1 k))
    (koszulOppositeTarget1_isKInjective k) f

def koszulShiftRegularModel2 (k : Type) [Field k] (n : ℤ) :=
  derivedHomShiftOnProjective (koszulBimodule2 k) (regularModule (dgAlgebra (data2 k)))
    (isKProjective_regularModule _) n

def koszulConeRegularModel2 (k : Type) [Field k] (f : (regularModule (dgAlgebra (data2 k))) ⟶ (regularModule (dgAlgebra (data2 k)))) :=
  derivedHomConeOnProjectives (koszulBimodule2 k) f
    (isKProjective_regularModule _) (isKProjective_regularModule _)

def koszulReverseShiftModel2 (k : Type) [Field k]
    (N : LeftModule (opposite (constantAlgebra (R := k) (Truncated k 4)))) (n : ℤ) :=
  derivedHomShiftOnInjective (oppositeBimodule (koszulBimodule2 k))
    (koszulOppositeTarget2_isKInjective k) N n

def koszulReverseConeModel2 (k : Type) [Field k]
    {N N' : LeftModule (opposite (constantAlgebra (R := k) (Truncated k 4)))} (f : N ⟶ N') :=
  derivedHomConeOnInjective (oppositeBimodule (koszulBimodule2 k))
    (koszulOppositeTarget2_isKInjective k) f

end
end MaoLuKoszulShift
