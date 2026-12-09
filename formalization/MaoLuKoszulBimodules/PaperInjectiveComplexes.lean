import MaoLuKoszulBimodules.CoinducedInjectivity
import MaoLuKoszulBimodules.InjectiveNullHomotopy

namespace MaoLuKoszulBimodules
open Module CategoryTheory CategoryTheory.Limits HomologicalComplex
open MaoLuDG MaoLuResolution MaoLuExt DGAlgebra
noncomputable section

theorem resolutionOrdinary_negative_isZero {k E : Type} [CommRing k] [CommRing E]
    [Algebra k E] {D : DGData k} {n : ℕ}
    (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S) (q : ℤ) (hq : q<0) :
    IsZero ((resolutionOrdinaryComplex S φ).X q) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro v w
  exact Subtype.ext ((zVector_negative hq v.property).trans (zVector_negative hq w.property).symm)

def paperExtNullHomotopy1 {k : Type} [Field k]
    {M : CochainComplex (ModuleCat (Truncated k 3)) ℤ}
    (hM : M.Acyclic) (f : M⟶paperExtComplex1 k) : Homotopy f 0 :=
  boundedBelowInjectiveNullHomotopy f hM (paperExtComponent1_injective)
    (resolutionOrdinary_negative_isZero (semiFree1 k) (zeroEndPresentation1 k).toAlgHom (-1) (by decide))
    (resolutionOrdinary_negative_isZero (semiFree1 k) (zeroEndPresentation1 k).toAlgHom)

def paperExtNullHomotopy2 {k : Type} [Field k]
    {M : CochainComplex (ModuleCat (Truncated k 4)) ℤ}
    (hM : M.Acyclic) (f : M⟶paperExtComplex2 k) : Homotopy f 0 :=
  boundedBelowInjectiveNullHomotopy f hM (paperExtComponent2_injective)
    (resolutionOrdinary_negative_isZero (semiFree2 k) (zeroEndPresentation2 k).toAlgHom (-1) (by decide))
    (resolutionOrdinary_negative_isZero (semiFree2 k) (zeroEndPresentation2 k).toAlgHom)

end
end MaoLuKoszulBimodules
