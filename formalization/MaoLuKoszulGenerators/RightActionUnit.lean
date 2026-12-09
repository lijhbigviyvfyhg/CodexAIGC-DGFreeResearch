import MaoLuKoszulGenerators.StrictReverseRegular
import MaoLuKoszulGenerators.RegularHomValues
import MaoLuKoszulAdjunction.CounitEvaluation

namespace MaoLuKoszulGenerators
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open CochainComplex.HomComplex MaoLuKoszulFunctors MaoLuKoszulAdjunction
noncomputable section
universe u
variable {R : Type u} [CommRing R] {A B : DGAlgebra.Algebra R}

/-- The actual regular-source counter-unit, followed by reverse evaluation.
This is a morphism over the complete opposite algebra. -/
def rightActionUnit (M : Bimod A B) :
    regularModule (opposite B) ⟶ (homOpGradedAction M (leftUnderlying M)).toModule :=
  counterUnit M (regularModule (opposite B)) ≫ homOpPrecomp M (strictReverseRegularIso M).inv

theorem rightActionUnit_value (M : Bimod A B) (r : ℤ) (b : B.X.X r) :
    (rightActionUnit M).hom.f r b = rightModuleOperator M r b := by
  apply Subtype.ext
  change (Cochain.ofHom (strictReverseRegularIso M).inv.hom).comp
    ((counterUnit M (regularModule (opposite B))).hom.f r b).val (zero_add r) = _
  apply Cochain.ext
  intro j q h
  rw [Cochain.zero_cochain_comp_v]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  change ((counterUnit M (regularModule (opposite B))).hom.f r b).val.v j q h
    ((strictReverseRegularIso M).inv.hom.f j m) = _
  rw [counterUnit_evaluate,regularHom_homogeneous_value,strictReverseRegularIso_inv_evaluate,smul_smul]
  rw [mul_comm j r,Int.units_mul_self,one_smul]
  rfl

end
end MaoLuKoszulGenerators
