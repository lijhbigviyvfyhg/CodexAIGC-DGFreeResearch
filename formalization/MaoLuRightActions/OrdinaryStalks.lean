import MaoLuRightActions.TruncatedActions
import MaoLuLocalTilting.StalkSupport

namespace MaoLuRightActions
open CategoryTheory HomologicalComplex Limits
noncomputable section
variable {S : Type} [CommRing S]

theorem doubleTrunc_supportedAt (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ) :
    MaoLuLocalTilting.SupportedAt ((K.truncLE p).truncGE p) p := by
  haveI : ((K.truncLE p).truncGE p).IsStrictlyGE p := by infer_instance
  haveI : ((K.truncLE p).truncGE p).IsStrictlyLE p := by infer_instance
  apply MaoLuLocalTilting.supportedAt_of_bounds
  · intro q hq
    exact CochainComplex.isZero_of_isStrictlyGE _ p q hq
  · intro q hq
    exact CochainComplex.isZero_of_isStrictlyLE _ p q hq

def supportedHomologyIso (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hs : MaoLuLocalTilting.SupportedAt K p) : K.homology p≅K.X p :=
  (ShortComplex.HomologyData.ofZeros (K.sc p)
    (MaoLuLocalTilting.supportedAt_d_eq_zero K p hs _ _)
    (MaoLuLocalTilting.supportedAt_d_eq_zero K p hs _ _)).left.homologyIso

theorem supportedHomology_naturality (K : CochainComplex (ModuleCat.{0} S) ℤ) (p : ℤ)
    (hs : MaoLuLocalTilting.SupportedAt K p) (f : K⟶K) :
    homologyMap f p≫(supportedHomologyIso K p hs).hom=(supportedHomologyIso K p hs).hom≫f.f p :=
  (ShortComplex.LeftHomologyMapData.ofZeros
    ((shortComplexFunctor (ModuleCat S) (ComplexShape.up ℤ) p).map f)
    (MaoLuLocalTilting.supportedAt_d_eq_zero K p hs _ _)
    (MaoLuLocalTilting.supportedAt_d_eq_zero K p hs _ _)
    (MaoLuLocalTilting.supportedAt_d_eq_zero K p hs _ _)
    (MaoLuLocalTilting.supportedAt_d_eq_zero K p hs _ _)).homologyMap_comm

end
end MaoLuRightActions
