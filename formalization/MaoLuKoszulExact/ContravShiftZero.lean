import MaoLuKoszulExact.ContravShiftValues
import MaoLuKoszulExact.OppositeShiftFormulas
import MaoLuKoszulExact.ShiftCochainZero
import MaoLuKoszulExact.ModuleHomTransportPrecomp
import MaoLuKoszulExact.ModuleShiftZeroComponents

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulShift MaoLuKoszulFunctors CochainComplex.HomComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

set_option maxHeartbeats 1200000 in
theorem homContravShiftNatIso_zero (M : Bimod A B) :
    homContravShiftNatIso M 0 = Functor.CommShift.isoZero (homOpContravariant M) ℤ := by
  have he : (homContravShiftNatIso M 0).inv =
      (Functor.CommShift.isoZero (homOpContravariant M) ℤ).inv := by
    apply NatTrans.ext
    funext X
    let N := X.unop
    change (homContravShiftNatIso M 0).inv.app (Opposite.op N) = _
    rw [oppositeCommShift_isoZero_inv_app]
    apply Mod_.hom_ext
    rw [Mod_.comp_hom']
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ↥(aLinearCochains N (leftUnderlying M) (q+0)) at z
    rw [homContravShiftNatIso_inv_f,HomologicalComplex.comp_f,ModuleCat.comp_apply,moduleShiftZero_hom_f]
    change moduleCochainLeftShift z 0 q (by omega) =
      moduleCochainComp (strictMapToModuleCocycle (moduleShiftZeroIso N).hom).val
        (((moduleHomComplex N (leftUnderlying M)).XIsoOfEq (add_zero q)).hom z) (zero_add q)
    have hz := congrArg (fun w : aLinearCochains (shiftModule N 0) (leftUnderlying M) (q+0) =>
      ((moduleHomComplex (shiftModule N 0) (leftUnderlying M)).XIsoOfEq (add_zero q)).hom w)
      (moduleCochainLeftShift_zero z)
    dsimp only at hz
    rw [moduleHomTransport_leftShift,moduleHomTransport_precomp] at hz
    exact hz
  have hi : (homContravShiftNatIso M 0).symm =
      (Functor.CommShift.isoZero (homOpContravariant M) ℤ).symm := Iso.ext he
  exact congrArg Iso.symm hi

end
end MaoLuKoszulExact

