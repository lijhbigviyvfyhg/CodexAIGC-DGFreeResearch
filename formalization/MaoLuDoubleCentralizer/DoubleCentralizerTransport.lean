import MaoLuDoubleCentralizer.InjectiveResolutionWitnesses
import MaoLuQuasiIsoPicard.DPicEquivalence

namespace MaoLuDoubleCentralizer
open Module CategoryTheory HomologicalComplex DGAlgebra MaoLuBimod
open MaoLuDG MaoLuResolution MaoLuExt MaoLuKoszulBimodules MaoLuDerivedTensor
noncomputable section

def originalDoubleCentralizerDerived1 (k : Type) [Field k] :
    Derived (dgAlgebra (data1 k))≌
      Derived (endDG (resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom)) :=
  (MaoLuScalar.quasiIsoStrictDerivedEquivalence (originalDoubleCentralizer1 k)
    (originalDoubleCentralizer1_quasiIso k)).symm

def originalDoubleCentralizerDerived2 (k : Type) [Field k] :
    Derived (dgAlgebra (data2 k))≌
      Derived (endDG (resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom)) :=
  (MaoLuScalar.quasiIsoStrictDerivedEquivalence (originalDoubleCentralizer2 k)
    (originalDoubleCentralizer2_quasiIso k)).symm

def originalDoubleCentralizerDPic1 (k : Type) [Field k] :
    DPic (dgAlgebra (data1 k))≃*
      DPic (endDG (resolutionExtModule (semiFree1 k) (zeroEndPresentation1 k).toAlgHom)) :=
  MaoLuQuasiIsoPicard.quasiIsoDPicEquiv (originalDoubleCentralizer1 k)
    (originalDoubleCentralizer1_quasiIso k)

def originalDoubleCentralizerDPic2 (k : Type) [Field k] :
    DPic (dgAlgebra (data2 k))≃*
      DPic (endDG (resolutionExtModule (semiFree2 k) (zeroEndPresentation2 k).toAlgHom)) :=
  MaoLuQuasiIsoPicard.quasiIsoDPicEquiv (originalDoubleCentralizer2 k)
    (originalDoubleCentralizer2_quasiIso k)

end
end MaoLuDoubleCentralizer
