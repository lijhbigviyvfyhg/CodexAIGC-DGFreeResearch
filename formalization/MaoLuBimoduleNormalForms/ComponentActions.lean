import MaoLuBimoduleNormalForms.CohomologyTransport
import MaoLuRightActions.RankOneAlgebraAction

namespace MaoLuBimoduleNormalForms
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

def componentActionRingHom {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) : S→+*Module.End S (K.X p) :=
  (ModuleCat.endRingEquiv (R := S) (K.X p)).toRingHom.comp
    ((functorEndRingHom (HomologicalComplex.eval (ModuleCat S) (ComplexShape.up ℤ) p) K).comp D.action)

theorem componentAction_base {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) (r : R) :
    componentActionRingHom D p (algebraMap R S r)=
      (Module.toModuleEnd S (K.X p)) (algebraMap R S r) := by
  change ((D.action (algebraMap R S r)).f p).hom = _
  rw [D.base]
  rfl

def rankOneComponentAlgEnd {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) (e : K.X p≃ₗ[S]S) : S→ₐ[R]S :=
  rankOneActionAlgHom (componentActionRingHom D p) e (componentAction_base D p)

theorem rankOneComponentAlgEnd_intertwines {K : CochainComplex (ModuleCat.{0} S) ℤ}
    (D : OrdinaryActionData (R := R) K) (p : ℤ) (e : K.X p≃ₗ[S]S) (s : S) (m : K.X p) :
    e ((D.action s).f p m)=rankOneComponentAlgEnd D p e s*e m :=
  rankOneActionAlgHom_intertwines (componentActionRingHom D p) e (componentAction_base D p) s m

end
end MaoLuBimoduleNormalForms
