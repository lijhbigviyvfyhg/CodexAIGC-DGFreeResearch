import MaoLuBimod.DerivedEnvelopingEquivalence
import MaoLuBimod.RightDerivedHom
import MaoLuInvariants

namespace MaoLuBimod.Examples
open CategoryTheory
noncomputable section

def A1 (R : Type) [CommRing R] : DGAlgebra.Algebra R := MaoLuExt.dgAlgebra (MaoLuDG.data1 R)
def A2 (R : Type) [CommRing R] : DGAlgebra.Algebra R := MaoLuExt.dgAlgebra (MaoLuDG.data2 R)

def rational_opposite1 := opposite (A1 ℚ)
def rational_opposite2 := opposite (A2 ℚ)
def integer_enveloping1 := enveloping (A1 ℤ) (A1 ℤ)
def characteristic2_enveloping2 := enveloping (A2 (ZMod 2)) (A2 (ZMod 2))
def rational_bimodule_equivalence1 := envelopingEquivalence (A1 ℚ) (A1 ℚ)
def rational_bimodule_equivalence2 := envelopingEquivalence (A2 ℚ) (A2 ℚ)
def rational_derived_equivalence1 := derivedEnvelopingEquivalence (A1 ℚ) (A1 ℚ)
def rational_derived_equivalence2 := derivedEnvelopingEquivalence (A2 ℚ) (A2 ℚ)
def characteristic2_bimodule_equivalence2 := envelopingEquivalence (A2 (ZMod 2)) (A2 (ZMod 2))
def rational_diagonal1 := diagonal (A1 ℚ)
def rational_diagonal2 := diagonal (A2 ℚ)

theorem rational_diagonal_augmentation1 : DGAlgebra.IsQuasiIso (diagonalResolution (A1 ℚ)).map :=
  diagonalResolution_quasiIso (A1 ℚ)
theorem rational_diagonal_augmentation2 : DGAlgebra.IsQuasiIso (diagonalResolution (A2 ℚ)).map :=
  diagonalResolution_quasiIso (A2 ℚ)
theorem integer_diagonal_augmentation1 : DGAlgebra.IsQuasiIso (diagonalResolution (A1 ℤ)).map :=
  diagonalResolution_quasiIso (A1 ℤ)
theorem characteristic2_diagonal_augmentation2 : DGAlgebra.IsQuasiIso (diagonalResolution (A2 (ZMod 2))).map :=
  diagonalResolution_quasiIso (A2 (ZMod 2))

theorem rational_bimodule_augmentation1 :
    QuasiIso (bimoduleResolutionMap (Bimod.regular (A1 ℚ))).hom :=
  bimoduleResolution_quasiIso (Bimod.regular (A1 ℚ))
theorem rational_bimodule_augmentation2 :
    QuasiIso (bimoduleResolutionMap (Bimod.regular (A2 ℚ))).hom :=
  bimoduleResolution_quasiIso (Bimod.regular (A2 ℚ))

local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

def rational_diagonal_dual_base1 : DerivedCategory (ModuleCat.{0} ℚ) := diagonalDualBase (A1 ℚ)
def rational_diagonal_dual_base2 : DerivedCategory (ModuleCat.{0} ℚ) := diagonalDualBase (A2 ℚ)
def rational_bimodule_rhom1 := bimoduleRHom (A1 ℚ) (A1 ℚ)
def rational_right_rhom2 := rightRHom (A2 ℚ)

def paper_bimodule_equivalence1 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :=
  envelopingEquivalence (A1 k) (A1 k)
def paper_bimodule_equivalence2 (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :=
  envelopingEquivalence (A2 k) (A2 k)

end
end MaoLuBimod.Examples
