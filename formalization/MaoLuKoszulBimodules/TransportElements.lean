import DGAlgebra.ModuleTransport
import MaoLuBimod.TensorElements

namespace MaoLuKoszulBimodules
open CategoryTheory MonoidalCategory HomologicalComplex DGAlgebra MaoLuBimod
noncomputable section
variable {k : Type} [CommRing k] {A : DGAlgebra.Algebra k}

theorem transported_action_element (M : LeftModule A) {K : Complex k} (e : M.X≅K)
    (i j q : ℤ) (h : i+j=q) (a : A.X.X i) (x : K.X j) :
    (actionMap (InternalModule.transport M e)).f q (tmul A.X K i j q h a x)=
      e.hom.f q ((actionMap M).f q (tmul A.X M.X i j q h a (e.inv.f j x))) := by
  change e.hom.f q ((actionMap M).f q
    ((A.X ◁ e.inv).f q (tmul A.X K i j q h a x)))=_
  rw [tmul_whiskerLeft]

end
end MaoLuKoszulBimodules
