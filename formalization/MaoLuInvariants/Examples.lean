import MaoLuInvariants.Koszul
import MaoLuInvariants.ExtLocal
import MaoLuInvariants.PointedDerived
import MaoLuInvariants.BimoduleDuality
import Mathlib.Algebra.Field.ZMod

namespace MaoLuInvariants
open MaoLuExt MaoLuDG MaoLu41 DGAlgebra CategoryTheory
noncomputable section

def rational_koszul1 := koszul1 ℚ
def rational_koszul2 := koszul2 ℚ
def integer_koszul1 := koszul1 ℤ
def integer_koszul2 := koszul2 ℤ
def rational_frobenius1 := extFrobenius1 ℚ
def rational_frobenius2 := extFrobenius2 ℚ
def integer_frobenius1 := extFrobenius1 ℤ
def integer_frobenius2 := extFrobenius2 ℤ
def rational_extAut1 := extAut1 ℚ
def rational_extAut2 := extAut2 ℚ
def characteristic2_extAut1 := extAut1 (ZMod 2)
def characteristic2_extAut2 := extAut2 (ZMod 2)
def rational_extDuality1 := extDuality1 ℚ
def rational_extDuality2 := extDuality2 ℚ
theorem rational_local1 : IsLocalRing (ExtZero (data1 ℚ)) := ext_local1 ℚ
theorem rational_local2 : IsLocalRing (ExtZero (data2 ℚ)) := ext_local2 ℚ
theorem rational_aut_nonisomorphic : ¬Nonempty (ExtAut1 ℚ ≃* ExtAut2 ℚ) := extAut_not_mulEquiv ℚ
theorem rational_int_aut_nonisomorphic :
    ¬Nonempty ((Multiplicative ℤ × ExtAut1 ℚ) ≃* (Multiplicative ℤ × ExtAut2 ℚ)) :=
  intProd_extAut_not_mulEquiv ℚ

theorem paper_aut_nonisomorphic (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ¬Nonempty (ExtAut1 k ≃* ExtAut2 k) := extAut_not_mulEquiv k

theorem rational_pointed_obstruction
    (F : HomotopyDerived (dgAlgebra (data1 ℚ)) ⥤ HomotopyDerived (dgAlgebra (data2 ℚ)))
    [F.Additive] [F.Linear ℚ] [F.Full] [F.Faithful] :
    ¬Nonempty (F.obj (trivialDerived (data1 ℚ)) ≅ trivialDerived (data2 ℚ)) :=
  no_trivial_preserving_fullyFaithful ℚ F

end
end MaoLuInvariants
