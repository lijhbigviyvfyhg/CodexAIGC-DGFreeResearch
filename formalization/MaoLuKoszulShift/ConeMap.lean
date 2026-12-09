import MaoLuKoszulShift.ConeCochains

namespace MaoLuKoszulShift
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

def homConeShiftedCochain (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    aLinearCochains (homOpGradedAction M (moduleCone f)).toModule
      (shiftModule (moduleCone (homOpPrecomp M f)) (-1)) 0 :=
  ⟨(homConeCochain M f).val.rightShift (-1) 0 (by omega),
    (isALinear_rightShift_iff _ (-1) 0 (by omega)).2 (homConeCochain M f).property⟩

theorem homConeShifted_closed (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    δ 0 1 (homConeShiftedCochain M f).val = 0 := by
  change δ 0 1 ((homConeCochain M f).val.rightShift (-1) 0 (by omega)) = 0
  rw [Cochain.δ_rightShift _ (-1) 0 1 (by omega) 0 (by omega),homConeCochain_closed,
    Cochain.rightShift_zero,smul_zero]

/-- Contravariant Hom sends the actual module cone to the shifted cone of
the reversed morphism; all maps retain the full opposite algebra action. -/
def homConeMap (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    (homOpGradedAction M (moduleCone f)).toModule ⟶
      shiftModule (moduleCone (homOpPrecomp M f)) (-1) :=
  strictMapOfALinearCochain (homConeShiftedCochain M f) (homConeShifted_closed M f)

theorem homConeMap_cochain (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N') :
    Cochain.ofHom (homConeMap M f).hom = (homConeShiftedCochain M f).val :=
  strictMapOfALinearCochain_cochain _ _

theorem homConeMap_component (M : Bimod A B) {N N' : LeftModule A} (f : N ⟶ N')
    (q : ℤ) (z : aLinearCochains (moduleCone f) (leftUnderlying M) q) :
    (homConeMap M f).hom.f q z = (homConeCochain M f).val.v q (q+ -1) rfl z := by
  have he := Cochain.congr_v (homConeMap_cochain M f) q q (add_zero q)
  change (Cochain.ofHom (homConeMap M f).hom).v q q (add_zero q) =
    ((homConeCochain M f).val.rightShift (-1) 0 (by omega)).v q q (add_zero q) at he
  rw [cochain_rightShift_v'] at he
  exact congrArg (fun g => g z) he

end
end MaoLuKoszulShift
