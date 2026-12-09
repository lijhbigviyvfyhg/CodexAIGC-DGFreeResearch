import MaoLuKoszulBidual.PaperCanonicalBidual

namespace MaoLuKoszulBidual
open CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod
open MaoLuKoszulFunctors MaoLuDG MaoLuExt MaoLuKoszulBimodules
noncomputable section

theorem strictBidualUnitRegular1_quasiIso (k : Type) [Field k] :
    IsQuasiIso ((strictBidualUnit (koszulBimodule1 k)).app (regularModule (dgAlgebra (data1 k)))) :=
  canonicalBidualRegular1_quasiIso k

theorem strictBidualUnitRegular2_quasiIso (k : Type) [Field k] :
    IsQuasiIso ((strictBidualUnit (koszulBimodule2 k)).app (regularModule (dgAlgebra (data2 k)))) :=
  canonicalBidualRegular2_quasiIso k

end
end MaoLuKoszulBidual
