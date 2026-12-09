import MaoLuKoszulBidual.EndOppositeComparison

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod MaoLuDual
open MaoLuKoszulFunctors MaoLuDoubleCentralizer
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulBimodules
noncomputable section

theorem oppositeLeftAction1_quasiIso (k : Type) [Field k] :
    QuasiIso (oppositeLeftActionChain (koszulBimodule1 k)) :=
  oppositeLeftAction_resolution_quasiIso (semiFree1 k) (zeroEndPresentation1 k).toAlgHom
    (originalDoubleCentralizer1_quasiIso k)

theorem oppositeLeftAction2_quasiIso (k : Type) [Field k] :
    QuasiIso (oppositeLeftActionChain (koszulBimodule2 k)) :=
  oppositeLeftAction_resolution_quasiIso (semiFree2 k) (zeroEndPresentation2 k).toAlgHom
    (originalDoubleCentralizer2_quasiIso k)

/-- The actual natural signed bidual evaluation is a quasi-isomorphism on the
actual regular original A modules, using the proved double centralizers. -/
theorem canonicalBidualRegular1_quasiIso (k : Type) [Field k] :
    IsQuasiIso (bidualEvaluation (koszulBimodule1 k) (regularModule (dgAlgebra (data1 k)))) :=
  bidualEvaluation_regular_quasiIso _ (oppositeLeftAction1_quasiIso k)

theorem canonicalBidualRegular2_quasiIso (k : Type) [Field k] :
    IsQuasiIso (bidualEvaluation (koszulBimodule2 k) (regularModule (dgAlgebra (data2 k)))) :=
  bidualEvaluation_regular_quasiIso _ (oppositeLeftAction2_quasiIso k)

end
end MaoLuKoszulBidual
