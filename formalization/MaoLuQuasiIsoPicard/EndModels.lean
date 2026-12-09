import MaoLuQuasiIsoPicard.DPicEquivalence

namespace MaoLuQuasiIsoPicard
open CategoryTheory HomologicalComplex DGAlgebra MaoLuExt MaoLuKoszulDual MaoLuDerivedTensor
noncomputable section

def endDPicModel1 (k : Type) [Field k] :
    DPic (endDG1 k) ≃* DPic (constantAlgebra (R := k) (Truncated k 3)) :=
  (quasiIsoDPicEquiv (koszulDualFormality1 k) (koszulDualFormality1_quasiIso k)).symm

def endDPicModel2 (k : Type) [Field k] :
    DPic (endDG2 k) ≃* DPic (constantAlgebra (R := k) (Truncated k 4)) :=
  (quasiIsoDPicEquiv (koszulDualFormality2 k) (koszulDualFormality2_quasiIso k)).symm

end
end MaoLuQuasiIsoPicard
