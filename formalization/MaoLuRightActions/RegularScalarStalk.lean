import MaoLuRightActions.RegularEndRings
import MaoLuRightActions.StrictScalarRing
import MaoLuCentralBimod.Fold

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules MaoLuExactModels
open MaoLuLocalTilting MaoLuCentralBimod MaoLuBimod
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

theorem regularScalarStalk_intertwines (s : S) :
    ordinaryMap (MaoLuCentralBimod.scalarEnd (regularModule (constantAlgebra (R := R) S)) s)≫
      (regularOrdinaryStalkIso (R := R) (S := S)).hom=
      (regularOrdinaryStalkIso (R := R) (S := S)).hom≫
        (single (ModuleCat S) (ComplexShape.up ℤ) 0).map (moduleRegularEndEquiv S s) := by
  apply HomologicalComplex.hom_ext
  intro q
  by_cases hq : q=0
  · subst q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (scalarLinear (regularModule (constantAlgebra (R := R) S)) 0 s x).val=s*x.val
    change (mulElem (constantAlgebra (R := R) S) 0 0 0 rfl (scalarElement s) x).val=s*x.val
    rw [constant_mulElem_val]
    rfl
  · exact (regularOrdinary_supported (R := R) (S := S) q hq).eq_of_src _ _

end
end MaoLuRightActions
