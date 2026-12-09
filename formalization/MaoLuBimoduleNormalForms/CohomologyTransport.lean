import MaoLuRightActions.DerivedConcentratedModels
import MaoLuRightActions.OrdinaryStalks

namespace MaoLuBimoduleNormalForms
open CategoryTheory HomologicalComplex DGAlgebra MaoLuKoszulDual MaoLuConstantModules Limits
open MaoLuBimod MaoLuRightActions
noncomputable section
variable {S : Type} [CommRing S]

/-- Actual cohomology comparison for the canonical smart-truncation zigzag. -/
def concentratedCohomologyIso (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) :
    ((K.truncLE p).truncGE p).homology p≅K.homology p := by
  letI : QuasiIso (K.ιTruncLE p) := concentrated_truncLE_quasiIso K p hK
  letI : QuasiIso ((K.truncLE p).πTruncGE p) := concentrated_truncGE_truncLE_quasiIso K p hK
  exact (asIso (homologyMap ((K.truncLE p).πTruncGE p) p)).symm≪≫asIso (homologyMap (K.ιTruncLE p) p)

/-- Rank one in actual cohomology gives an actual rank-one component of the
canonical one-degree model. All maps are native S-linear isomorphisms. -/
def concentratedComponentIso (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hK : ∀ q : ℤ, q≠p → IsZero (K.homology q)) (e : K.homology p≃ₗ[S]S) :
    ((K.truncLE p).truncGE p).X p≅ModuleCat.of S S :=
  (supportedHomologyIso _ p (doubleTrunc_supportedAt K p)).symm≪≫
    concentratedCohomologyIso K p hK≪≫e.toModuleIso

theorem supported_hom_ext_at {K L : CochainComplex (ModuleCat.{0} S) ℤ} (p : ℤ)
    (hs : MaoLuLocalTilting.SupportedAt K p) (f g : K⟶L) (h : f.f p=g.f p) : f=g := by
  apply HomologicalComplex.Hom.ext
  funext q
  by_cases hq : q=p
  · subst q
    exact h
  · exact (hs q hq).eq_of_src _ _

end
end MaoLuBimoduleNormalForms
