import MaoLuRightActions.OrdinaryBimoduleMaps

namespace MaoLuBimoduleNormalForms
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules
open MaoLuBimod MaoLuRightActions
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def ordinaryBimoduleIso {K L : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (E : OrdinaryActionData (R := R) L)
    (e : K≅L) (he : ∀ s : S, D.action s≫e.hom=e.hom≫E.action s) : D.bimodule≅E.bimodule := by
  let F := (ModuleCat.restrictScalars (algebraMap R S)).mapHomologicalComplex (ComplexShape.up ℤ)
  let f := ordinaryBimoduleMap D E e.hom he
  exact Bimod.isoOfIso (P := D.bimodule) (Q := E.bimodule) (F.mapIso e) f.left_act_hom f.right_act_hom

end
end MaoLuBimoduleNormalForms
