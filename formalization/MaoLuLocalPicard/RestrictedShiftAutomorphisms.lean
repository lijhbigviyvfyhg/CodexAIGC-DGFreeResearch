import MaoLuLocalPicard.TiltingScalarFaithfulness
import MaoLuBimoduleNormalForms.RestrictedCentralScalars
import MaoLuShiftTwists.ShiftProducts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace MaoLuLocalPicard
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions MaoLuCentralBimod MaoLuTwistFaithful MaoLuDerivedTensor MaoLuBimoduleNormalForms
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem restrictedCentral_right_element_zero (M : LeftModule (constantAlgebra (R := k) S))
    (φ : S→ₐ[k]S) (s : S) (hs : φ s=0) :
    (rightElementAction _ _ (constantElement (R := k) s)).app (restrictedCentral M φ)=0 := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rw [right_element_component]
  change (restrictedCentral M φ).actRight.f q
    (tmul M.X (constantAlgebra (R := k) S).X q 0 q (add_zero q) m (scalarElement s))=0
  rw [restrictedCentral_right,hs,scalarLinear_apply]
  have hzero : scalarElement (R := k) (0 : S)=0 := rfl
  rw [hzero,TensorProduct.zero_tmul,map_zero]

theorem restrictedShift_left_kFlat (n : ℤ) (φ : S→ₐ[k]S) :
    IsKFlat ((forgetRightAction _ _).obj (restrictedCentral (shiftedRegular (R := k) (S := S) n) φ)) :=
  (centralShift_kFlat n).1

/-- A kernel element of the actual reconstructed endomorphism annihilates the
actual right action. Tensoring with the actual inverse forces it to vanish. -/
theorem tilting_restrictedShift_endomorphism_injective (n : ℤ) (φ : S→ₐ[k]S)
    (hP : IsTwoSidedTilting (constantAlgebra (R := k) S)
      ((toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular (R := k) (S := S) n) φ))) :
    Function.Injective φ := by
  have hker (s : S) (hs : φ s=0) : s=0 :=
    tilting_leftFlat_right_scalar_faithful _ (restrictedShift_left_kFlat n φ) hP s
      (restrictedCentral_right_element_zero _ φ s hs)
  intro x y hxy
  have hz : φ (x-y)=0 := by rw [map_sub,hxy,sub_self]
  exact sub_eq_zero.mp (hker (x-y) hz)

def tiltingRestrictedShiftAutomorphism [FiniteDimensional k S] (n : ℤ) (φ : S→ₐ[k]S)
    (hP : IsTwoSidedTilting (constantAlgebra (R := k) S)
      ((toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular (R := k) (S := S) n) φ))) : S≃ₐ[k]S :=
  AlgEquiv.ofBijective φ ⟨tilting_restrictedShift_endomorphism_injective n φ hP,
    (LinearMap.injective_iff_surjective (f := φ.toLinearMap)).mp
      (tilting_restrictedShift_endomorphism_injective n φ hP)⟩

end
end MaoLuLocalPicard
