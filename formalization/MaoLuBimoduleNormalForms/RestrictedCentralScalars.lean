import MaoLuBimoduleNormalForms.ScalarActionData
import MaoLuRightActions.ConstantMorphisms
import MaoLuCentralBimod.BimoduleScalars

namespace MaoLuBimoduleNormalForms
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions MaoLuCentralBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def restrictedCentral (M : LeftModule (constantAlgebra (R := R) S)) (φ : S→ₐ[R]S) :
    Bimod (constantAlgebra (R := R) S) (constantAlgebra S) :=
  InternalBimodule.restrictRightObj (constantAlgebraMap φ) (centralBimodule M)

theorem restrictedCentral_left (M : LeftModule (constantAlgebra (R := R) S)) (φ : S→ₐ[R]S)
    (q : ℤ) (s : S) (m : M.X.X q) :
    (restrictedCentral M φ).actLeft.f q
      (tmul (constantAlgebra (R := R) S).X M.X 0 q q (zero_add q) (scalarElement s) m)=scalarLinear M q s m :=
  central_left_scalar M q s m

theorem restrictedCentral_right (M : LeftModule (constantAlgebra (R := R) S)) (φ : S→ₐ[R]S)
    (q : ℤ) (s : S) (m : M.X.X q) :
    (restrictedCentral M φ).actRight.f q
      (tmul M.X (constantAlgebra (R := R) S).X q 0 q (add_zero q) m (scalarElement s))=
        scalarLinear M q (φ s) m := by
  change (centralBimodule M).actRight.f q
    ((M.X ◁ constantMap φ).f q
      (tmul M.X (constantAlgebra (R := R) S).X q 0 q (add_zero q) m (scalarElement s)))=_
  erw [tmul_whiskerLeft M.X (constantMap φ)]
  exact central_right_scalar M q (φ s) m

def scalarCentralUnderlyingIso (M : LeftModule (constantAlgebra (R := R) S)) (φ : S→ₐ[R]S) :
    (scalarActionData (ordinaryComplex M) φ).bimodule.X≅(restrictedCentral M φ).X := by
  change restrictedComplex (R := R) (ordinaryComplex M)≅M.X
  exact ordinaryForgetIso M

/-- The scalar right action is the actual restriction of the central right
action along the specified algebra homomorphism. Both actions are checked. -/
def scalarCentralBimoduleIso (M : LeftModule (constantAlgebra (R := R) S)) (φ : S→ₐ[R]S) :
    (scalarActionData (ordinaryComplex M) φ).bimodule≅restrictedCentral M φ :=
  Bimod.isoOfIso (P := (scalarActionData (ordinaryComplex M) φ).bimodule) (Q := restrictedCentral M φ)
    (scalarCentralUnderlyingIso M φ) (by
    apply constant_left_hom_of_elements (S := S)
    intro q a m
    have ha : a=scalarElement a.val := Subtype.ext rfl
    rw [ha]
    change (actionMap (fromOrdinaryObject (R := R) (ordinaryComplex M))).f q
      (tmul _ _ 0 q q (zero_add q) (scalarElement a.val) m)=
        (restrictedCentral M φ).actLeft.f q (tmul _ _ 0 q q (zero_add q) (scalarElement a.val) m)
    erw [ordinary_left_element (R := R) (ordinaryComplex M)]
    exact (restrictedCentral_left M φ q a.val m).symm) (by
    apply constant_right_hom_of_elements (S := S)
    intro q a m
    have ha : a=scalarElement a.val := Subtype.ext rfl
    rw [ha]
    change (leftAsRightAction (B := constantAlgebra (R := R) S) (scalarActionData (ordinaryComplex M) φ).opModule).f q
      (tmul _ _ q 0 q (add_zero q) m (scalarElement a.val))=
        (restrictedCentral M φ).actRight.f q (tmul _ _ q 0 q (add_zero q) m (scalarElement a.val))
    erw [(scalarActionData (ordinaryComplex M) φ).right_element]
    rw [scalarActionData_action]
    exact (restrictedCentral_right M φ q a.val m).symm)

end
end MaoLuBimoduleNormalForms
