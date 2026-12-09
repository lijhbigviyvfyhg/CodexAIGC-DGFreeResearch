import MaoLuLocalPicard.PicardClassification
import MaoLuQuasiIsoPicard.EndModels

namespace MaoLuLocalPicard
open CategoryTheory DGAlgebra MaoLuKoszulDual MaoLuExt MaoLuDerivedTensor MaoLuQuasiIsoPicard MaoLu41
noncomputable section
variable (k : Type) [Field k]

def endDPicClassification1 : DPic (endDG1 k)≃*(Multiplicative ℤ × G1 k) :=
  (endDPicModel1 k).trans (truncated3DPicMatrixEquiv k).symm

def endDPicClassification2 : DPic (endDG2 k)≃*(Multiplicative ℤ × G2 k) :=
  (endDPicModel2 k).trans (truncated4DPicMatrixEquiv k).symm

end
end MaoLuLocalPicard
