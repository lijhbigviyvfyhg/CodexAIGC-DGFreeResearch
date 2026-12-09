import MaoLuExtKernelGraphs.DerivedScalarTransport
import MaoLuExtKernelGraphs.PaperGraphs

namespace MaoLuExtKernelGraphs
open CategoryTheory MonoidalCategory DGAlgebra MaoLuBimod MaoLuRightActions
open CategoryTheory.Limits
open MaoLuKoszulDual MaoLuCentralBimod MaoLuConstantModules MaoLuBimoduleNormalForms
noncomputable section
variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem restrictedShiftEndomorphism_injective_of_rightAction
    (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra (R := k) S))
    (n : ℤ) (φ : S →ₐ[k] S)
    (e : (toDerivedBimodule _ _).obj P ≅
      (toDerivedBimodule _ _).obj (restrictedCentral (shiftedRegular n) φ))
    (hρ : Function.Injective (fun s : S => (toDerived (constantAlgebra (R := k) S)).map
      (rightScalarModuleMap P s))) : Function.Injective φ := by
  have hker (s : S) (hs : φ s = 0) : s = 0 := by
    let A := constantAlgebra (R := k) S
    let Q := toDerivedBimodule A A
    let F := derivedForgetRightAction A A
    let η := derivedForgetRightActionFactors A A
    let N := restrictedCentral (shiftedRegular (R := k) (S := S) n) φ
    let μ := derivedRightScalarNatRingHom (R := k) (S := S) s
    have hsN : rightScalarModuleMap N s = 0 := by
      rw [rightScalarModuleMap_eq_accepted]
      apply Mod_.hom_ext
      rw [rightScalarLeftMap_hom, MaoLuLocalPicard.restrictedCentral_right_element_zero _ φ s hs]
      rfl
    have hN : μ.app (Q.obj N) = 0 := by
      change (derivedRightScalarNatRingHom (R := k) (S := S) s).app (Q.obj N) = 0
      rw [derivedRightScalar_strict, hsN, (toDerived A).map_zero]
      simp only [comp_zero, zero_comp]
    have hP : μ.app (Q.obj P) = 0 := by
      apply (cancel_mono (F.map e.hom)).1
      rw [← μ.naturality e.hom, hN]
      simp only [comp_zero, zero_comp]
    have hraw : (toDerived A).map (rightScalarModuleMap P s) = 0 := by
      have hr : η.hom.app P ≫ (toDerived A).map (rightScalarModuleMap P s) ≫ η.inv.app P = 0 := by
        rw [← derivedRightScalar_strict]
        exact hP
      apply (cancel_epi (η.hom.app P)).1
      apply (cancel_mono (η.inv.app P)).1
      simpa only [Category.assoc, comp_zero, zero_comp] using hr
    apply hρ
    change (toDerived A).map (rightScalarModuleMap P s) = (toDerived A).map (rightScalarModuleMap P 0)
    rw [hraw, rightScalarModuleMap_zero, (toDerived A).map_zero]
  intro x y hxy
  have hzero : φ (x-y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (hker (x-y) hzero)

def regularShiftRightAutomorphism [Nontrivial S] [FiniteDimensional k S]
    (P : Bimod (constantAlgebra (R := k) S) (constantAlgebra (R := k) S)) (n : ℤ)
    (e : (toDerived (constantAlgebra (R := k) S)).obj (InternalBimodule.toLeftModule P) ≅
      ((toDerived (constantAlgebra (R := k) S)).obj (regularModule (constantAlgebra (R := k) S)))⟦-n⟧)
    (hρ : Function.Injective (fun s : S => (toDerived (constantAlgebra (R := k) S)).map
      (rightScalarModuleMap P s))) : S ≃ₐ[k] S := by
  let φ := regularShiftRightEndomorphism P n e
  let E := constantAlgebra (R := k) S
  let v : (toDerivedBimodule E E).obj P ≅
      (toDerivedBimodule E E).obj (restrictedCentral (shiftedRegular (-n)) φ) :=
    regularShiftFullTwistedStalkIso P n e ≪≫
      (toDerivedBimodule E E).mapIso (twistedStalkRestrictedShiftIso n φ)
  have hi : Function.Injective φ := restrictedShiftEndomorphism_injective_of_rightAction P (-n) φ v hρ
  exact AlgEquiv.ofBijective φ ⟨hi, (LinearMap.injective_iff_surjective (f := φ.toLinearMap)).1 hi⟩

end
end MaoLuExtKernelGraphs
