import MaoLuKoszulExact.ShiftInverseComponents
import MaoLuKoszulExact.ModuleShiftCancelComponents
import MaoLuKoszulExact.ModuleHomTransport
import MaoLuKoszulExact.NativeModuleShiftMap

namespace MaoLuKoszulExact
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual MaoLuKoszulShift MaoLuKoszulFunctors
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

set_option maxHeartbeats 1200000 in
theorem homContravShiftNatIso_inv_f (M : Bimod A B) (N : LeftModule A) (n q : ℤ)
    (z : aLinearCochains N (leftUnderlying M) (q+n)) :
    ((homContravShiftNatIso M n).inv.app (Opposite.op N)).hom.f q z =
      moduleCochainLeftShift z (-n) q (by omega) := by
  rw [homContravShiftNatIso_inv_app,cancelShiftPair_hom_app]
  rw [Mod_.comp_hom',HomologicalComplex.comp_f,ModuleCat.comp_apply]
  have hs := nativeModuleShift_map_f ((homNegativeShiftPair M n).hom.app (Opposite.op N)) n q
  simp only [hs]
  change ((shiftFunctorCompIsoId (LeftModule (opposite B)) (-n) n (neg_add_cancel n)).hom.app
    ((homOpGradedAction M (shiftModule N (-n))).toModule)).hom.f q
      ((signedHomShiftIso M N (-n)).hom.hom.f (q+n) z) = _
  rw [moduleShiftCancel_hom_f]
  have hz := signedHomShift_component_leftShift M N (-n) (q+n) z
  simp only [hz]
  exact moduleHomTransport_leftShift z (-n) ((q+n)+(-n)) rfl q (by omega)

end
end MaoLuKoszulExact






