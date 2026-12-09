import MaoLuKoszulBidual.ResidueAction

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuDoubleCentralizer
open MaoLuDG MaoLuResolution MaoLuExt MaoLuInvariants MaoLuKoszulDual MaoLuKoszulBimodules
noncomputable section
variable {k E : Type} [CommRing k] [CommRing E] [Algebra k E]
variable {D : DGData k} {n : ℕ}

def residueSocleModuleIso (S : FiniteSemiFree D n) (φ : E→ₐ[k]zeroEnd S)
    (c : Fin n) (hc : c.val=0) (ψ : E→ₐ[k]k)
    (hscalar : ∀ (s : E) (r : k), (φ s).val (scalarVector c r)=ψ s • scalarVector c r)
    (hI : IsIso (leftOperatorRestriction S φ c hc ψ hscalar)) :
    regularModule (dgAlgebra D) ≅ residueDoubleHomModule S φ ψ := by
  letI : IsIso (residueSocleModuleMap S φ c hc ψ hscalar).hom :=
    residueOppositeChain_isIso S φ c hc ψ hscalar hI
  exact moduleIsoOfUnderlying (residueSocleModuleMap S φ c hc ψ hscalar)

def residueSocleModuleIso1 (k : Type) [Field k] :
    regularModule (dgAlgebra (data1 k)) ≅
      residueDoubleHomModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom constant3 :=
  residueSocleModuleIso (semiFree1 k) (zeroEndPresentation1 k).toAlgHom 0 rfl constant3
    (polynomialEndMap_scalarVector (semiFree1 k) (shift1 k) shift1_cube rfl (by decide))
    (paperSocleComparison1_isIso k)

def residueSocleModuleIso2 (k : Type) [Field k] :
    regularModule (dgAlgebra (data2 k)) ≅
      residueDoubleHomModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom constant4 :=
  residueSocleModuleIso (semiFree2 k) (zeroEndPresentation2 k).toAlgHom 0 rfl constant4
    (polynomialEndMap_scalarVector (semiFree2 k) (shift2 k) shift2_fourth rfl (by decide))
    (paperSocleComparison2_isIso k)

end
end MaoLuKoszulBidual
