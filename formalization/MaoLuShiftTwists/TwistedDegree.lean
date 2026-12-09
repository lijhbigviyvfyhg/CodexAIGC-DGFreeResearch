import MaoLuShiftTwists.ShiftedGraphIso

namespace MaoLuShiftTwists
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual
open MaoLuBimod MaoLuCentralBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def rightTwistedShiftLeftIso (σ : S ≃ₐ[R] S) (n : ℤ) :
    (forgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).obj (rightTwistedShift σ n) ≅
      shiftedRegular (R := R) (S := S) n := centralLeftIso (shiftedRegular n)

def rightTwistedShiftDerivedLeftIso (σ : S ≃ₐ[R] S) (n : ℤ) :
    (derivedForgetRightAction (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).obj
        ((toDerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).obj (rightTwistedShift σ n)) ≅
      (toDerived (constantAlgebra (R := R) S)).obj (shiftedRegular n) :=
  (derivedForgetRightActionFactors _ _).app (rightTwistedShift σ n) ≪≫
    (toDerived _).mapIso (rightTwistedShiftLeftIso σ n)

theorem rightTwistedShift_degree [Nontrivial S] (σ τ : S ≃ₐ[R] S) (n m : ℤ)
    (e : (toDerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).obj (rightTwistedShift σ n) ≅
      (toDerivedBimodule (constantAlgebra (R := R) S) (constantAlgebra (R := R) S)).obj (rightTwistedShift τ m)) :
    n = m :=
  eq_shift_of_derivedIso n m ((rightTwistedShiftDerivedLeftIso σ n).symm ≪≫
    (derivedForgetRightAction _ _).mapIso e ≪≫ rightTwistedShiftDerivedLeftIso τ m)

end
end MaoLuShiftTwists
